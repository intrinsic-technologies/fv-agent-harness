import Harness.Proofs.ServiceHistorySuffix

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.History.Machine
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open ToolsArgs (slotSP libSpill)
open JobChannel.Controller (word word32 natWord32 widen32 shrink32)

variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]
  {s t u a b : X86.State σ} {m m' m'' : σ} {x y : Word}
  {P Q : Nat → Prop} {n i j k : Nat} {bs xs ys : Bytes} {c : Region}
variable {r : Routine} {state : History.State} {v : History.State × Bytes} {pc : Nat}
open _root_.JobChannel.Harness
variable {proj body tail : Bytes}

def LocalSlot (r : Routine) (s : X86.State σ) (x : Word) (n : Nat) :=
  (stackPtr s).toNat - r.slots*8 ≤ x.toNat ∧ x.toNat + n ≤ (stackPtr s).toNat - 48

theorem Work.slot (h : Work r c s t pc) (p : LocalSlot r s x n) : Writable x n := by
  have lim := r.bounds
  have space := h.space
  unfold Space at space
  unfold LocalSlot at p
  right; omega

theorem Guarded.localStore [Separate σ] (h : Guarded r c s t pc) {value : BitVec n}
    (w : PutBlock t u j x value) (p : LocalSlot r s x (n/8))
    (whole : n % 8 = 0 := by decide) (size : n ≤ 128 := by decide) :
    Guarded r c s u j ∧ Delta t.external u.external (Span x (n/8)) ∧
      memLoad u.external x n = value := by
  have lim := r.bounds
  have space := h.space
  have ok := h.slot p
  unfold Space at space
  unfold LocalSlot at p
  obtain ⟨a,b,k⟩ := h.store w ok (by unfold Span LocalWrite; intros; left; omega) (by omega)
  exact ⟨a,b,k whole size⟩

theorem Work.slotBelow (h : Work r c s t pc) (p : LocalSlot r s x n)
    (d : Delta m m' (Span x n)) : Delta m m' (Below s r.depth) := by
  have lim := r.bounds
  have space := h.space
  unfold Space at space
  unfold LocalSlot at p
  exact d.widen (by unfold Below Span; intros; omega)

namespace Admission

def cur (s : X86.State σ) : Word := slotSP s 8

theorem curPos (h : Work .send code s t pc) :
    (cur s).toNat = (stackPtr s).toNat - 64 := h.space.slot 8 (by decide)

theorem remPos (h : Work .send code s t pc) :
    (cur s + 8).toNat = (stackPtr s).toNat - 56 := by
  have pos := curPos h
  have space := h.space
  change Space s 320 at space
  unfold Space at space
  have eq : (cur s+8).toNat = (cur s).toNat + 8 := addr _ 8 (by omega)
  omega

theorem curSlot (h : Work .send code s t pc) : LocalSlot .send s (cur s) 8 := by
  have pos := curPos h
  have space : Space s 320 := h.space
  unfold Space at space
  change (stackPtr s).toNat - 120 ≤ _ ∧ _
  omega

theorem remSlot (h : Work .send code s t pc) : LocalSlot .send s (cur s + 8) 4 := by
  have pos := remPos h
  have space : Space s 320 := h.space
  unfold Space at space
  change (stackPtr s).toNat - 120 ≤ _ ∧ _
  omega

theorem curAddr (h : Work .send code s t pc) : gpr t 5 + 0xffffffffffffffc8 = cur s := by
  rw [h.bp]
  simp only [cur,slotSP,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  rfl

theorem remAddr (h : Work .send code s t pc) : gpr t 5 + 0xffffffffffffffd0 = cur s + 8 := by
  rw [h.bp]
  simp only [cur,slotSP,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  rfl

theorem readCur (h : Work .send code s t pc) :
    DataReadable t (gpr t 5 + 0xffffffffffffffc8) 8 := by
  rw [curAddr h]; exact h.saved.live.read (.inl (h.slot (curSlot h)))

theorem readRem (h : Work .send code s t pc) :
    DataReadable t (gpr t 5 + 0xffffffffffffffd0) 4 := by
  rw [remAddr h]; exact h.saved.live.read (.inl (h.slot (remSlot h)))

theorem stackFields (h : Work .send code s t pc) (fields : Fields m state)
    (d : Delta m m' (Below s 320)) : Fields m' state := by
  have space : Space s 320 := h.space
  unfold Space at space
  exact fields.move d (by unfold Free Below; intros; omega)

theorem makeView (h : Work .send code s t pc)
    (src : Static t.external Routine.send.input (proj ++ tail))
    (sz : (proj ++ tail).length ≤ 0x200000)
    (ptr : memLoad t.external (cur s) 64 = bump Routine.send.input proj.length)
    (len : memLoad t.external (cur s + 8) 32 = word32 tail.length) :
    View t.external (cur s) (bump Routine.send.input proj.length) tail := by
  have pos := curPos h
  have space : Space s 320 := h.space
  unfold Space at space
  rw [List.length_append] at sz
  refine ⟨by omega,?_,ptr,len,src.data.tail⟩
  have eq : (bump Routine.send.input proj.length).toNat = 0x100de7db0 + proj.length :=
    addr _ _ (by change 0x100de7db0 + _ < _; omega)
  omega

end Admission

end JobChannel.HTTPS.Agent.ServiceElf.History.Machine
