import Kernel.Proofs.DmaRun
import Kernel.Proofs.EgressRunPostedTx
import Kernel.Proofs.RxPostSelect
import Kernel.Proofs.RunSecurity

namespace Kernel.Proofs.Direct.DmaRun
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Proofs.Checked.Ena
open RunSecurity
open scoped Service
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
openEnaInternals

variable {cfg : Ena.Config} {m n : Ram} {a len p id : Nat} {f : ByteArray}
  {d z : Ena.Device} {q : IoQueue}

private def pushByte (m : Ram) (a i : Nat) (b : ByteArray) : Option (ForInStep ByteArray) := do
  let v ← peek m (BitVec.ofNat 64 (a + i))
  return .yield (b.push v)

private theorem read_count (is : List Nat) (b : ByteArray)
    (h : forIn is b (pushByte m a) = some f) : f.size = b.size + is.length := by
  induction is generalizing b with
  | nil =>
    rw [List.forIn_nil] at h
    have eq : b = f := Option.some.inj h
    rw [eq]
    rfl
  | cons i is ih =>
    rw [List.forIn_cons] at h
    obtain ⟨step,hstep,hs⟩ := RxPost.selected h
    unfold pushByte at hstep
    obtain ⟨v,_,hv⟩ := RxPost.selected hstep
    have eq : ForInStep.yield (b.push v) = step := Option.some.inj hv
    subst step
    have next := ih (b.push v) hs
    have size : (b.push v).size = b.size + 1 := by simp
    rw [next,size,List.length_cons]
    omega

theorem read_size (h : readBytes m a len = some f) : f.size = len := by
  have eq : readBytes m a len =
      forIn (List.range len) (ByteArray.emptyWithCapacity len) (pushByte m a) := by
    simp only [readBytes, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
      Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one, List.range_eq_range', bind_pure]
    rfl
  rw [eq] at h
  rw [read_count _ _ h, List.length_range]
  exact Nat.zero_add _

private theorem read_range (hi : a + len ≤ 2^64)
    (eq : Frame (⟨BitVec.ofNat 64 a,len⟩ : PhysRange).contains m n) :
    readBytes n a len = readBytes m a len := by
  apply Service.read_agree
  intro i lt
  apply eq
  change (BitVec.ofNat 64 a).toNat ≤ (BitVec.ofNat 64 (a+i)).toNat ∧
    (BitVec.ofNat 64 (a+i)).toNat < (BitVec.ofNat 64 a).toNat + len
  rw [addr_nat (by omega),addr_nat (by omega)]
  omega

def TxBytes (p id len : Nat) (a : Addr) : Prop :=
  (⟨Tx.descriptorAtRank p, 16⟩ : PhysRange).contains a ∨
  (⟨Tx.bufferAddr id, len⟩ : PhysRange).contains a

private theorem bind_ok {α β : Type} {v : Option α} {g : α → Option β} {x : α} {y : β}
    (sel : v = some x) (out : g x = some y) : (v >>= g) = some y := by
  rw [sel]
  exact out

private theorem guard_ok {β : Type} {p : Prop} [Decidable p] {g : Unit → Option β} {y : β}
    (hp : p) (out : g () = some y) : ((guard p : Option Unit) >>= g) = some y := by
  simpa [guard,hp] using out

theorem read_tx (hit : readTx cfg d m q = some (id,f)) (current : d.tx = some q)
    (posted : EgressRun.PostedTx d m q.head id) (hi : id < 32) (sz : f.size ≤ 2048)
    (eq : Frame (TxBytes q.head id f.size) m n) :
    readTx cfg z n q = some (id,f) := by
  obtain ⟨r,queue,_,sqBase,depth⟩ := posted.queue
  have qr := Option.some.inj (queue.symm.trans current)
  subst r
  obtain ⟨desc,bytes,addr⟩ := posted.descriptor
  have atSq : ringEntry enaTxSqBase q.depth 16 q.head = enaTxSqBase + 16 * (q.head % 256) := by
    rw [ringEntry,depth,Nat.mul_comm (q.head % 256)]
  have atBuf : field desc 8 6 = enaTxBufBase + 2048 * id := by
    rw [addr,Tx.bufferAddr,addr_nat]
    change 0x1620000 + 2048 * id < 2^64
    omega
  dsimp only [readTx] at hit ⊢
  obtain ⟨sq,hq,read⟩ := RxPost.selected hit
  have sqEq := Option.some.inj (hq.symm.trans sqBase)
  subst sq
  obtain ⟨ring,read⟩ := RxPost.passed read
  obtain ⟨cmd,old,read⟩ := RxPost.selected read
  rw [atSq] at old
  have cmdEq := Option.some.inj (old.symm.trans bytes)
  subst cmd
  obtain ⟨valid,read⟩ := RxPost.passed read
  obtain ⟨payload,ok,same⟩ := RxPost.selected read
  obtain ⟨hid,hf⟩ := Prod.mk.inj (Option.some.inj same)
  subst payload
  have header : readBytes n (ringEntry enaTxSqBase q.depth 16 q.head) 16 = some desc := by
    rw [atSq]
    apply Eq.trans _ bytes
    apply read_range
    · change 0x1604000 + 16 * (q.head % 256) + 16 ≤ 2^64
      omega
    · exact eq.mono (fun _ hp => .inl hp)
  have frame : readBytes n (field desc 8 6) (field desc 0 4 % 65536) = some f := by
    apply Eq.trans _ ok
    rw [atBuf,← read_size ok]
    apply read_range
    · change 0x1620000 + 2048 * id + f.size ≤ 2^64
      omega
    · exact eq.mono (fun _ hp => .inr hp)
  exact bind_ok sqBase (guard_ok ring (bind_ok header (guard_ok valid
    (bind_ok frame (congrArg (fun j => some (j,f)) hid)))))

theorem read_tx_stage (s : Kernel.Proofs.Checked.Ena.Step cfg n)
    (hit : readTx cfg d m q = some (id,f)) (current : d.tx = some q)
    (posted : EgressRun.PostedTx d m q.head id) (hi : id < 32) (sz : f.size ≤ 2048)
    (eq : Frame (TxBytes q.head id f.size) m n) (stage : Frame InputByte n s.ram) :
    readTx cfg s.nic s.ram q = some (id,f) := by
  apply read_tx hit current posted hi sz
  apply eq.trans
  apply stage.mono
  rintro _ (desc | buf)
  · exact descriptor_input desc
  · exact buffer_input hi ⟨buf.1,Nat.lt_of_lt_of_le buf.2 (Nat.add_le_add_left sz _)⟩

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {k j : Nat}

variable [Kernel.Proofs.NetworkConfig]

theorem tx_change (change : DmaChange w e sig b k (steppedWith e sig b k) n)
    (owe : Kernel.Proofs.Checked.Tx.owed KernelLinkMap.pinned (traceWith e sig b) (obsWith e sig b) j k p)
    (pub : Tx.publication KernelLinkMap.pinned pin w
      (traceWith e sig b) (obsWith e sig b) j p id f) :
    Frame (TxBytes p id f.size) (steppedWith e sig b k).cpu.external n := by
  have ram : (steppedWith e sig b k).cpu.external = (traceWith e sig b k).cpu.external :=
    (raised_fields (sig k) (traceWith e sig b k)).2.2.2.2.1
  rw [ram]
  exact change.owed j p id f owe pub

theorem admin_change (hb : Booted pin w e b)
    (change : DmaChange w e sig b k (steppedWith e sig b k) n)
    {cmd : Ena.DestroyCommand}
    (owe : Tx.owedDestroyAt KernelLinkMap.pinned (traceWith e sig b) (obsWith e sig b) k cmd) :
    let a := steppedWith e sig b k
    let addr := ringEntry (a.nic.cfg.dmaBase + 0x1000) 32 64 cmd.index
    readBytes n addr 64 = readBytes a.cpu.external addr 64 := by
  have ram : (steppedWith e sig b k).cpu.external = (traceWith e sig b k).cpu.external :=
    (raised_fields (sig k) (traceWith e sig b k)).2.2.2.2.1
  have base : (steppedWith e sig b k).nic.cfg.dmaBase = enaDmaBase := by
    rw [Ena.Config.dmaBase,(config hb sig k).1]
    rfl
  dsimp only [ringEntry]
  rw [ram,base,Nat.mul_comm _ 64]
  apply read_range
  · change 0x1601000 + 64 * (cmd.index % 32) + 64 ≤ 2^64
    omega
  · exact change.destroy cmd owe

end Kernel.Proofs.Direct.DmaRun
