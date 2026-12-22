import Kernel.Proofs.EgressRunDecode
import Kernel.Proofs.NicBarRead
import Kernel.Proofs.DmaRunInputs
import Kernel.Proofs.BusMemoryWords
import X86Proofs.Program.ReadWrite.LE

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.EgressRun
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

variable {m : Ram} {a : Addr} {p n : Nat} {s : TraceStates} {o : TraceEvents}
  {j : Nat} {w : InitialWorld} {f : ByteArray}

omit [Kernel.Proofs.NetworkConfig] in
private theorem dword (m : Ram) (a : Addr) (low : a.toNat + 4 ≤ 2^30) :
    (memLoad m a 32).toNat = (ramReadU32 m a).toNat := by
  let b : Uart.Bus := { ram := m, status := 0 }
  exact congrArg BitVec.toNat ((BusMemory.load_ram b a 32 low).symm.trans
    (BusMemory.load_dword b a low))

omit [Kernel.Proofs.NetworkConfig] in
private theorem qword (m : Ram) (a : Addr) (low : a.toNat + 8 ≤ 2^30) :
    (memLoad m a 64).toNat = (ramReadU64 m a).toNat := by
  let b : Uart.Bus := { ram := m, status := 0 }
  exact congrArg BitVec.toNat ((BusMemory.load_ram b a 64 low).symm.trans
    (BusMemory.load_word b a low))

omit [Kernel.Proofs.NetworkConfig] in
private theorem byte_of_load {k : Nat} {g : Nat → UInt8}
    (value : (memLoad m a (8 * k)).toNat = leNat k g)
    (i : Nat) (hi : i < k) (present : (peek m (a + BitVec.ofNat 64 i)).isSome) :
    peek m (a + BitVec.ofNat 64 i) = some (g i) := by
  rw [memLoad_toNat] at value
  have same : memByte m (a + BitVec.ofNat 64 i) = g i := by
    apply UInt8.toNat_inj.mp
    rw [← leNat_byte k _ hi, ← value, leNat_byte _ _ hi]
  change (peek m (a + BitVec.ofNat 64 i)).getD 0 = g i at same
  cases eq : peek m (a + BitVec.ofNat 64 i) with
  | none => rw [eq] at present; contradiction
  | some x => rw [eq] at same; exact congrArg some same

omit [Kernel.Proofs.NetworkConfig] in
private theorem word_layout (p n : Nat) (len : n ≤ 1514) :
    leNat 4 (fun i => (wire p n)[i]!) =
      0x1c000000 + (1 - (p / 256) % 2) * 2 ^ 24 + n ∧
    leNat 4 (fun i => (wire p n)[4+i]!) = 0 ∧
    leNat 8 (fun i => (wire p n)[8+i]!) = (Tx.bufferAddr 0).toNat := by
  refine ⟨wire_control p n len,rfl,?_⟩
  change 0 + 256 * (0 + 256 * (0x62 + 256 * (1 + 256 * (0 + 256 * (0 + 256 *
    (0 + 256 * (0 + 256 * 0))))))) = (Tx.bufferAddr 0).toNat
  decide

theorem descriptor_bytes (pub : Tx.publication KernelLinkMap.pinned pin w s o j p 0 f)
    (back : ∀ i < 16, (peek (s j).cpu.external (Tx.descriptorAtRank p + BitVec.ofNat 64 i)).isSome)
    (i : Nat) (hi : i < 16) :
    peek (s j).cpu.external (Tx.descriptorAtRank p + BitVec.ofNat 64 i) =
      some (wire p f.size)[i]! := by
  obtain ⟨_,_,_,_,_,_,len,ctrl,metadata,addr,_⟩ := pub
  obtain ⟨first,second,last⟩ := word_layout p f.size len
  have low : (Tx.descriptorAtRank p).toNat + 16 ≤ 2^30 := by
    unfold Tx.descriptorAtRank enaTxSqBase enaDmaBase
    rw [addr_nat (by omega)]
    omega
  have present := back i hi
  by_cases a : i < 4
  · exact byte_of_load ((dword _ _ (by omega)).trans (ctrl.trans first.symm)) i a present
  by_cases b : i < 8
  · obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le (show 4 ≤ i by omega)
    subst i
    rw [BitVec.ofNat_add, ← BitVec.add_assoc] at present ⊢
    have small : (Tx.descriptorAtRank p + 4).toNat + 4 ≤ 2^30 := by
      simp only [BitVec.toNat_add,BitVec.reduceToNat]
      omega
    exact byte_of_load (k := 4) ((dword _ _ small).trans (metadata.trans second.symm)) u (by omega) present
  · obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le (show 8 ≤ i by omega)
    subst i
    rw [BitVec.ofNat_add, ← BitVec.add_assoc] at present ⊢
    have small : (Tx.descriptorAtRank p + 8).toNat + 8 ≤ 2^30 := by
      simp only [BitVec.toNat_add,BitVec.reduceToNat]
      omega
    exact byte_of_load (k := 8) ((qword _ _ small).trans ((congrArg BitVec.toNat addr).trans last.symm))
      u (by omega) present

open scoped Service
openEnaInternals

def Input (p n : Nat) (a : Addr) : Prop :=
  (⟨Tx.descriptorAtRank p, 16⟩ : PhysRange).contains a ∨
  (⟨Tx.bufferAddr 0, n⟩ : PhysRange).contains a

omit [Kernel.Proofs.NetworkConfig] in
theorem Input.dma (h : Input p n a) (len : n ≤ 1514) : DmaRun.InputByte a := by
  rcases h with h | h
  · exact DmaRun.descriptor_input h
  · exact DmaRun.buffer_input (id := 0) (by decide)
      ⟨h.1, Nat.lt_of_lt_of_le h.2 (Nat.add_le_add_left (show n ≤ 2048 by omega) _)⟩

structure WireAt (m : Ram) (p : Nat) (f : ByteArray) : Prop where
  lo : 0 < f.size
  hi : f.size ≤ 1514
  desc : ∀ i < 16, peek m (Tx.descriptorAtRank p + BitVec.ofNat 64 i) =
    some (wire p f.size)[i]!
  payload : ∀ i : Fin f.size, peek m (Tx.bufferAddr 0 + BitVec.ofNat 64 i.val) = some f[i.val]

theorem WireAt.published (pub : Tx.publication KernelLinkMap.pinned pin w s o j p 0 f)
    (back : ∀ i < 16, (peek (s j).cpu.external (Tx.descriptorAtRank p + BitVec.ofNat 64 i)).isSome) :
    WireAt (s j).cpu.external p f := by
  refine ⟨?_,pub.2.2.2.2.2.2.1,descriptor_bytes pub back,payload_at_publish pub⟩
  have lo := (PacketFilter.allowedEgressFrame_spec pub.2.2.2.2.2.2.2.2.2.2.1).1
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem WireAt.frame {r : Ram} (h : WireAt m p f) (keep : Frame (Input p f.size) m r) :
    WireAt r p f := by
  refine ⟨h.lo,h.hi,fun i hi => (keep _ (.inl ?_)).trans (h.desc i hi),
    fun i => (keep _ (.inr ?_)).trans (h.payload i)⟩
  · dsimp only [PhysRange.contains, Tx.descriptorAtRank, enaTxSqBase, enaDmaBase]
    rw [← BitVec.ofNat_add, addr_nat (by omega), addr_nat (by omega)]
    omega
  · have hi := h.hi
    dsimp only [PhysRange.contains, Tx.bufferAddr, enaTxBufBase, enaDmaBase]
    rw [← BitVec.ofNat_add, addr_nat (by omega), addr_nat (by omega)]
    omega

omit [Kernel.Proofs.NetworkConfig] in
theorem WireAt.after {e : PlatformEnv} {sig : SignalSchedule} {b : PlatformState} {t : BusCpu}
    (h : WireAt t.external.ram p f) (cpu : BusStep e (steppedWith e sig b j) t)
    (keep : Frame DmaRun.InputByte t.external.ram (complete e (steppedWith e sig b j) t).1.cpu.external) :
    WireAt (traceWith e sig b (j+1)).cpu.external p f := by
  rw [(next_trace cpu.retire).1]
  exact h.frame (keep.mono (fun _ ha => ha.dma h.hi))

omit [Kernel.Proofs.NetworkConfig] in
theorem WireAt.reads (h : WireAt m p f) :
    readBytes m (enaTxSqBase + 16 * (p % 256)) 16 = some (wire p f.size) ∧
    readBytes m enaTxBufBase f.size = some f := by
  constructor
  · apply NicBar.readBytes_eq (data := wire p f.size)
    intro i hi
    rw [BitVec.ofNat_add]
    exact h.desc i hi
  · apply NicBar.readBytes_eq
    intro i hi
    rw [BitVec.ofNat_add, getElem!_pos f i hi]
    exact h.payload ⟨i,hi⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem WireAt.decode {cfg : Ena.Config} {d : Ena.Device} {q : Ena.IoQueue}
    (h : WireAt m p f) (dma : cfg.dma = c6iMetalLayout.nicDma) (empty : d.ctrl.txPending = [])
    (sq : q.sqBase = some enaTxSqBase) (cq : q.cqBase = enaTxCqBase)
    (depth : q.depth = 256) (head : q.head = p) :
    readTx cfg d m q = some (0,f) :=
  EgressRun.decode dma empty sq cq depth head h.lo h.hi h.reads.1 h.reads.2

end Kernel.Proofs.Direct.EgressRun
