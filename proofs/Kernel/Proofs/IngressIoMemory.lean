import Kernel.Proofs.DmaRunRead

namespace Kernel.Proofs.Direct.RunIngress
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Proofs.Checked.Ena
open Service (Both)
open scoped Service
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

openEnaInternals

variable {cfg : Ena.Config} {m n : Ram} {s : Kernel.Proofs.Checked.Ena.Step cfg m} {t : Kernel.Proofs.Checked.Ena.Step cfg n}

structure IoMemory (cfg : Ena.Config) (m n : Ram) : Prop where
  dma : cfg.dma = c6iMetalLayout.nicDma
  bar : cfg.mmioBase = 0xa8000000#64
  agree : ∀ a, cfg.writable a → ¬ Excluded a → peek m a = peek n a
  presence : ∀ a, cfg.writable a → (peek m a).isSome = (peek n a).isSome

namespace IoMemory

theorem base (h : IoMemory cfg m n) : cfg.dmaBase = 0x1600000 := by
  rw [Ena.Config.dmaBase,h.dma]
  rfl

private theorem outside {p : Addr} (high : 0x1600000 ≤ p.toNat)
    (cq : p.toNat < 0x1605000 ∨ 0x1606000 ≤ p.toNat)
    (pool : p.toNat < 0x1610000 ∨ 0x1620000 ≤ p.toNat) : ¬ Excluded p := by
  rintro (⟨_,lo,hi⟩ | ⟨stack,_⟩ | ⟨lo,hi,_⟩)
  · change 0x1610000 ≤ p.toNat at lo
    change p.toNat < 0x1620000 at hi
    omega
  · change _ ∧ p.toNat < 0x1209000 at stack
    omega
  · change 0x1605000 ≤ p.toNat at lo
    change p.toNat < 0x1606000 at hi
    omega

theorem bar_read (h : IoMemory cfg m n) {off len : Nat} (hi : off + len ≤ barSize) :
    readBytes m (cfg.mmioBase.toNat + off) len = readBytes n (cfg.mmioBase.toNat + off) len := by
  apply Service.read_agree
  intro i hi'
  rw [Nat.add_assoc]
  apply h.agree _ (.inr (Service.bar_inside cfg (by omega)))
  have b := Service.bar_bound cfg
  have bar : cfg.mmioBase.toNat = 0xa8000000 := by rw [h.bar]; rfl
  apply outside <;> rw [addr_nat (by omega)] <;> omega

theorem reg (h : IoMemory cfg m n) {off len : Nat} (hi : off + len ≤ barSize) :
    regWord cfg m off len = regWord cfg n off len := by
  unfold regWord
  rw [h.bar_read hi]

theorem events (h : IoMemory cfg m n) : barEvents cfg m = barEvents cfg n := by
  have aux (l : List Nat) (hl : ∀ x ∈ l, x ∈ triggers) :
      l.filterMap (capture cfg m) = l.filterMap (capture cfg n) := by
    induction l with
    | nil => rfl
    | cons x xs ih =>
      have read : capture cfg m x = capture cfg n x := by
        unfold capture
        rw [h.bar_read]
        have hx := hl x (.head _)
        simp only [triggers,List.mem_cons,List.not_mem_nil,or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      rw [List.filterMap_cons,List.filterMap_cons,read,ih (fun _ hy => hl _ (.tail _ hy))]
  exact aux _ (fun _ hi => hi)

theorem dma_read (h : IoMemory cfg m n) {a len : Nat}
    (lo : cfg.dmaBase ≤ a) (hi : a + len ≤ cfg.dmaBase + 0x30000)
    (cq : a + len ≤ cfg.dmaBase + 0x5000 ∨ cfg.dmaBase + 0x6000 ≤ a)
    (pool : a + len ≤ cfg.dmaBase + 0x10000 ∨ cfg.dmaBase + 0x20000 ≤ a) :
    readBytes m a len = readBytes n a len := by
  apply Service.read_agree
  intro j hj
  rw [h.base] at lo hi cq pool
  apply h.agree
  · left
    rw [h.dma]
    unfold PhysRange.contains
    rw [addr_nat (by omega)]
    change 0x1600000 ≤ a + j ∧ a + j < 0x1a00000
    omega
  · apply outside <;> rw [addr_nat (by omega)] <;> omega

theorem aq (h : IoMemory cfg m n) (head : Nat) :
    readBytes m (ringEntry (cfg.dmaBase + 0x1000) 32 64 head) 64 =
    readBytes n (ringEntry (cfg.dmaBase + 0x1000) 32 64 head) 64 := by
  unfold ringEntry
  apply h.dma_read <;> omega

theorem rx_sq (h : IoMemory cfg m n) (head : Nat) :
    readBytes m (ringEntry (cfg.dmaBase + 0x6000) 256 16 head) 16 =
    readBytes n (ringEntry (cfg.dmaBase + 0x6000) 256 16 head) 16 := by
  unfold ringEntry
  apply h.dma_read <;> omega

private def push (m : Ram) (a i : Nat) (b : ByteArray) : Option (ForInStep ByteArray) := do
  let v ← peek m (BitVec.ofNat 64 (a+i))
  return .yield (b.push v)

private theorem present (h : IoMemory cfg m n) {a len : Nat} (ok : cfg.inDma a len = true) :
    (readBytes m a len).isSome = (readBytes n a len).isSome := by
  have loop (r : Ram) : readBytes r a len =
      forIn (List.range len) (ByteArray.emptyWithCapacity len) (push r a) := by
    simp only [readBytes,Std.Legacy.Range.forIn_eq_forIn_range',Std.Legacy.Range.size,
      Nat.sub_zero,Nat.add_sub_cancel,Nat.div_one,List.range_eq_range',bind_pure]
    rfl
  have byte (i : Nat) (hi : i < len) :
      (peek m (BitVec.ofNat 64 (a+i))).isSome = (peek n (BitVec.ofNat 64 (a+i))).isSome := by
    apply h.presence
    left
    have endDma := cfg.dmaBelowHole
    change cfg.dma.base.toNat + cfg.dma.size ≤ 0xa8000000 at endDma
    simp [Ena.Config.inDma,Ena.Config.dmaBase,Ena.Config.dmaEnd] at ok
    have lo := of_decide_eq_true ok.1
    have up := of_decide_eq_true ok.2
    unfold PhysRange.contains
    rw [addr_nat (by omega)]
    omega
  have go (xs : List Nat) (u v : ByteArray) (hi : ∀ i ∈ xs, i < len) :
      (forIn xs u (push m a)).isSome = (forIn xs v (push n a)).isSome := by
    induction xs generalizing u v with
    | nil => rfl
    | cons i xs ih =>
      rw [List.forIn_cons,List.forIn_cons]
      have eq := byte i (hi i (.head _))
      cases hm : peek m (BitVec.ofNat 64 (a+i)) <;>
        cases hn : peek n (BitVec.ofNat 64 (a+i)) <;> rw [hm,hn] at eq
      · have l : push m a i u = none := by unfold push; rw [hm]; rfl
        have r : push n a i v = none := by unfold push; rw [hn]; rfl
        rw [l,r]
        rfl
      · contradiction
      · contradiction
      · rename_i x y
        have l : push m a i u = some (.yield (u.push x)) := by unfold push; rw [hm]; rfl
        have r : push n a i v = some (.yield (v.push y)) := by unfold push; rw [hn]; rfl
        rw [l,r]
        exact ih (u.push x) (v.push y) (fun j hj => hi j (.tail _ hj))
  rw [loop,loop]
  exact go (List.range len) (ByteArray.emptyWithCapacity len) (ByteArray.emptyWithCapacity len)
    (fun i hi => List.mem_range.mp hi)

private theorem validate (h : IoMemory cfg m n) (a len : Nat) (test : Bool)
    (bound : test → cfg.inDma a len) :
    (test && (readBytes m a len).isSome) = (test && (readBytes n a len).isSome) := by
  cases test with
  | false => rfl
  | true => exact congrArg (fun b => true && b) (h.present (bound rfl))

theorem host (h : IoMemory cfg m n) (a : Nat) :
    hostValid cfg m a = hostValid cfg n a :=
  h.validate a 196 (cfg.inDma a 196) id

theorem rss (h : IoMemory cfg m n) (cmd : ByteArray) :
    rssValid cfg m cmd = rssValid cfg n cmd :=
  h.validate (field cmd 8 8) 512
    (field cmd 3 1 &&& 4 != 0 && field cmd 4 4 == 512 && cfg.inDma (field cmd 8 8) 512 &&
      field cmd 24 4 == 7) (by
        intro ht
        simp only [Bool.and_eq_true] at ht
        exact ht.1.2)

private theorem inputs (h : IoMemory cfg m n) : Frame DmaRun.InputByte m n := by
  intro a ha
  unfold DmaRun.InputByte at ha
  apply Eq.symm
  apply h.agree
  · left
    rw [h.dma]
    change 0x1600000 ≤ a.toNat ∧ a.toNat < 0x1a00000
    omega
  · apply outside <;> omega

theorem tx_fetch (h : IoMemory cfg m n) {d f : Ena.Device} {q : IoQueue}
    {id : Nat} {frame : ByteArray} (queue : d.tx = some q)
    (wire : EgressRun.PostedTx d m q.head id) (small : id < 32)
    (size : frame.size ≤ 2048) (hs : readTx cfg d m q = some (id,frame)) :
    readTx cfg f n q = some (id,frame) := by
  apply DmaRun.read_tx hs queue wire small size
  apply h.inputs.mono
  rintro _ (desc | buf)
  · exact DmaRun.descriptor_input desc
  · exact DmaRun.buffer_input small ⟨buf.1,Nat.lt_of_lt_of_le buf.2 (Nat.add_le_add_left size _)⟩

theorem tx_read (h : IoMemory cfg m n) {d f : Ena.Device} {q : IoQueue}
    {id : Nat} {frame : ByteArray} (queue : d.tx = some q)
    (wire : EgressRun.PostedTx d m q.head id) (small : id < 32)
    (size : frame.size ≤ 2048) (hs : readTx cfg d m q = some (id,frame)) :
    readTx cfg d m q = readTx cfg f n q :=
  hs.trans (h.tx_fetch queue wire small size hs).symm

end IoMemory

end Kernel.Proofs.Direct.RunIngress
