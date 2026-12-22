import Harness.Proofs.ServiceDecodeAddCapacity
set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2200000
namespace JobChannel.HTTPS.Agent.ServiceElf.Decode
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open _root_.JobChannel.Harness
open ToolsArgs (slotSP savedMemory libSpill writePrefix)
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]
  {s t u v : X86.State σ} {m m' : σ} {i j k a stop pc : Nat} {x : Word}
  {raw buf bs xs ys : Bytes} {chunks : List Bytes}

variable {P Q : Nat → Prop} {c : Region} {ancestor : X86.State σ} {n l : Nat}
variable {num size tag id data : Nat}

structure SlotWrite (m m' : σ) (x : Word) (n : Nat) : Prop where
  change : Changed m m' (SpanAt x 4)
  value : field32 m' x n

theorem SlotWrite.earlier {x y : Word} (w : SlotWrite m m' x n)
    (prev : field32 m y k)
    (sep : x.toNat+4 ≤ y.toNat ∨ y.toNat+4 ≤ x.toNat) (low : y.toNat+4 ≤ 2^64) :
    field32 m' y k :=
  (w.change.load _ _ low (by unfold SpanAt; intros; omega)).trans prev

theorem addedFields {m0 m1 m2 m3 m4 m5 m6 m7 : σ} (parent : ReplyArgs ancestor) (row : num < 8)
    (w0 : SlotWrite m0 m1 (frameAt ancestor 480) (num+1))
    (w1 : SlotWrite m1 m2 (recordAt ancestor num 0) (tag))
    (w2 : SlotWrite m2 m3 (recordAt ancestor num 4) (id))
    (w3 : SlotWrite m3 m4 (recordAt ancestor num 8) (data))
    (w4 : SlotWrite m4 m5 (recordAt ancestor num 12) (xs.length))
    (w5 : SlotWrite m5 m6 (recordAt ancestor num 16) (ys.length))
    (w6 : SlotWrite m6 m7 (frameAt ancestor 476) (size + added id xs ys))
    : Added ancestor m7 num size tag id data xs ys := by
  have := parent.depth
  have := parent.room.2
  have := parent.localNat 480 (by decide)
  have := parent.localNat 476 (by decide)
  have := parent.recordNat row (k := 0) (by decide)
  have := parent.recordNat row (k := 4) (by decide)
  have := parent.recordNat row (k := 8) (by decide)
  have := parent.recordNat row (k := 12) (by decide)
  have := parent.recordNat row (k := 16) (by decide)
  refine ⟨?_,w6.value,?_,?_,?_,?_,?_⟩
  · have v := w0.value
    have v := w1.earlier v (by omega) (by omega)
    have v := w2.earlier v (by omega) (by omega)
    have v := w3.earlier v (by omega) (by omega)
    have v := w4.earlier v (by omega) (by omega)
    have v := w5.earlier v (by omega) (by omega)
    have v := w6.earlier v (by omega) (by omega)
    exact v
  · have v := w1.value
    have v := w2.earlier v (by omega) (by omega)
    have v := w3.earlier v (by omega) (by omega)
    have v := w4.earlier v (by omega) (by omega)
    have v := w5.earlier v (by omega) (by omega)
    have v := w6.earlier v (by omega) (by omega)
    exact v
  · have v := w2.value
    have v := w3.earlier v (by omega) (by omega)
    have v := w4.earlier v (by omega) (by omega)
    have v := w5.earlier v (by omega) (by omega)
    have v := w6.earlier v (by omega) (by omega)
    exact v
  · have v := w3.value
    have v := w4.earlier v (by omega) (by omega)
    have v := w5.earlier v (by omega) (by omega)
    have v := w6.earlier v (by omega) (by omega)
    exact v
  · have v := w4.value
    have v := w5.earlier v (by omega) (by omega)
    have v := w6.earlier v (by omega) (by omega)
    exact v
  · have v := w5.value
    have v := w6.earlier v (by omega) (by omega)
    exact v

theorem AddArgs.slotArea (h : AddArgs s ancestor num size tag id data xs ys)
    (row : num < 8) (loc : ∀ j, SpanAt x 4 j → AddWrites ancestor num j) :
    Area x 4 := by
  have z := h.aboveBatch x.toNat row (loc _ (by unfold SpanAt; omega))
  have e := h.aboveBatch (x.toNat + 3) row (loc _ (by unfold SpanAt; omega))
  have := h.room.1
  have := h.parent.room.2
  exact .inr (.inl (by omega))

variable [Separate σ]

theorem AddArgs.stageWord (h : AddArgs s ancestor num size tag id data xs ys)
    (row : num < 8) (p : Callee s t i (AddWrites ancestor num))
    (loc : ∀ j, SpanAt x 4 j → AddWrites ancestor num j)
    {value : BitVec 32} (w : PutBlock t u j x value) (eq : value = BitVec.ofNat 32 k) :
    Callee s u j (AddWrites ancestor num) ∧ SlotWrite t.external u.external x k := by
  obtain ⟨q,d,e⟩ := p.store w (h.slotArea row loc) (fun j v => .inr (loc j v))
    (by decide) (by decide)
  exact ⟨q,d,e.trans eq⟩

omit [Separate σ] [Bindings] [PhysicalMemory σ] translation events [MemoryModel σ] [DataModel σ] in
theorem recordOffset (k : Nat) (eq : (-480#64) + BitVec.ofNat 64 k = -BitVec.ofNat 64 (472-l)) :
    frameAt ancestor 480 + (rowIndex num <<< (2 : Nat)) + BitVec.ofNat 64 k = recordAt ancestor num l := by
  rw [frameAt,recordAt,BitVec.add_assoc (slotSP ancestor 1),
    BitVec.add_comm (-BitVec.ofNat 64 480),← BitVec.add_assoc (slotSP ancestor 1),BitVec.add_assoc]
  exact congrArg (_ + ·) eq

end JobChannel.HTTPS.Agent.ServiceElf.Decode
