import Harness.Proofs.ServiceHistoryBraces

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.History.Machine.Admission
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

variable {edits extra : List Nat} {p : Word} {d : Nat}

def Cell (s : X86.State σ) (m : σ) (i : Nat) (x : Word) :=
  memLoad m (slotSP s i) 64 = x

def Slot (i : Nat) := 9 ≤ i ∧ i ≤ 15
instance (i : Nat) : Decidable (Slot i) := inferInstanceAs (Decidable (9 ≤ i ∧ i ≤ 15))

theorem slotPos (h : Work .send code s t pc) (i : Nat) (valid : Slot i := by decide) :
    (slotSP s i).toNat = (stackPtr s).toNat - i*8 :=
  h.space.slot i (by change i*8 ≤ 320; unfold Slot at valid; omega)

theorem slotOK (h : Work .send code s t pc) (i : Nat) (valid : Slot i := by decide) :
    LocalSlot .send s (slotSP s i) 8 := by
  have pos := slotPos h i valid
  have depth : Space s 320 := h.space
  unfold Space at depth
  unfold Slot at valid
  change (stackPtr s).toNat - 120 ≤ _ ∧ _
  omega

theorem slotRead (h : Work .send code s t pc) (i : Nat) (valid : Slot i := by decide) :
    DataReadable t (slotSP s i) 8 := h.saved.live.read (.inl (h.slot (slotOK h i valid)))

theorem slotWrite (h : Work .send code s t pc) (i : Nat) (valid : Slot i := by decide) :
    DataWritable t (slotSP s i) 8 := h.saved.live.write (h.slot (slotOK h i valid))

theorem slotAddr (h : Work .send code s t pc) (i : Nat) (offset : Word)
    (eq : ∀ z : Word, (z - 8) + offset = z - word (i*8)) :
    gpr t 5 + offset = slotSP s i := by
  rw [h.bp]
  change (stackPtr s - 8) + _ = _
  rw [eq]
  clear eq
  induction i with
  | zero => simp [slotSP,Controller.word]
  | succ i ih =>
    rw [slotSP,← ih,Nat.succ_mul,Controller.word,BitVec.ofNat_add]
    simp only [Controller.word,BitVec.sub_eq_add_neg,BitVec.neg_add,BitVec.add_assoc]
    rfl

structure Block (s t u : X86.State σ) (pc : Nat) (edits : List Nat) : Prop
    extends Guarded .send code s u pc where
  stackOnly : Delta t.external u.external (Below s 320)
  cells : ∀ i, Slot i → i ∉ edits → memLoad u.external (slotSP s i) 64 = memLoad t.external (slotSP s i) 64
  rbx : gpr u 3 = gpr t 3
  r14 : gpr u 14 = gpr t 14

theorem Block.cell (h : Block s t u pc edits) (v : Cell s t.external i x)
    (valid : Slot i := by decide) (free : i ∉ edits := by decide) : Cell s u.external i x :=
  (h.cells i valid free).trans v

theorem Flow.block (h : Flow s t u pc) : Block s t u pc [] := by
  refine ⟨h.toGuarded,h.writes.widen (fun _ v => v.1),?_,h.rbx,h.r14⟩
  intro i valid _
  have pos := slotPos h.toWork i valid
  have depth : Space s 320 := h.space
  unfold Space at depth
  unfold Slot at valid
  exact h.writes.load _ _ (by omega) (by unfold Scratch; intros; omega)

theorem Block.source (h : Block s t u pc edits) (src : Static t.external x xs) :
    Static u.external x xs := src.below h.stackOnly h.space

theorem addr9 (h : Work .send code s t pc) : gpr t 5 + 0xffffffffffffffc0 = slotSP s 9 :=
  slotAddr h 9 _ (by intro z; simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]; rfl)

theorem addr10 (h : Work .send code s t pc) : gpr t 5 + 0xffffffffffffffb8 = slotSP s 10 :=
  slotAddr h 10 _ (by intro z; simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]; rfl)

theorem addr11 (h : Work .send code s t pc) : gpr t 5 + 0xffffffffffffffb0 = slotSP s 11 :=
  slotAddr h 11 _ (by intro z; simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]; rfl)

theorem addr12 (h : Work .send code s t pc) : gpr t 5 + 0xffffffffffffffa8 = slotSP s 12 :=
  slotAddr h 12 _ (by intro z; simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]; rfl)

theorem addr13 (h : Work .send code s t pc) : gpr t 5 + 0xffffffffffffffa0 = slotSP s 13 :=
  slotAddr h 13 _ (by intro z; simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]; rfl)

theorem addr14 (h : Work .send code s t pc) : gpr t 5 + 0xffffffffffffff98 = slotSP s 14 :=
  slotAddr h 14 _ (by intro z; simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]; rfl)

theorem addr15 (h : Work .send code s t pc) : gpr t 5 + 0xffffffffffffff90 = slotSP s 15 :=
  slotAddr h 15 _ (by intro z; simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]; rfl)

end JobChannel.HTTPS.Agent.ServiceElf.History.Machine.Admission
