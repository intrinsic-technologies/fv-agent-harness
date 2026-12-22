import Harness.Proofs.ServiceDecodeDocForest
import Harness.Proofs.ServiceDecodeRow

set_option autoImplicit false
namespace JobChannel.HTTPS.Agent.ServiceElf.Decode.Doc
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary

variable {σ : Type} [PhysicalMemory σ] {m m' : σ} {i j l n stop : Nat}
    {raw : Bytes} {book book' : Archive} {r : Node}

theorem Forest.empty (m : σ) (raw : Bytes) (book : Archive) (i j : Nat) :
    Forest m raw book i i j := by
  refine ⟨Nat.le_refl i, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals intro a lo hi; omega

private theorem Forest.childBounds (h : Forest m raw book i n j) {a : Nat}
    (lo : i ≤ a) (up : a < n) :
    ∀ k ∈ (book a).kids, (book a).index < k.index ∧ k.index < (book a).next := by
  rw [h.index a lo up]
  intro k mem
  obtain ⟨left, right, _⟩ := h.kids a lo up k mem
  exact ⟨left, right⟩

theorem Forest.move [Bindings] [Translate_Linear_To_Physical.Semantics σ]
    [Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ] {P : Nat → Prop}
    (h : Forest m raw book i n j) (top : n ≤ 65537) (hi : j ≤ 4194304)
    (d : Changed m m' P) (off : ∀ k, Protected i n j k → ¬ P k)
    (le : j ≤ l) (agree : ∀ a, i ≤ a → a < n → book' a = book a) :
    Forest m' raw book' i n l := by
  refine ⟨h.range, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals intro a lo up; rw [agree a lo up]
  · exact h.index a lo up
  · exact h.below a lo up
  · exact Nat.le_trans (h.stop a lo up) le
  · exact h.shape a lo up
  · have right := h.below a lo up
    have endPos := h.stop a lo up
    refine (h.row a lo up).move (Nat.le_trans right top) (Nat.le_trans endPos hi)
      (h.shape a lo up).advance (h.childBounds lo up) d ?_
    intro k mem
    apply off k
    rw [h.index a lo up] at mem
    unfold Protected at mem ⊢
    omega
  · intro k mem
    obtain ⟨left, right, same⟩ := h.kids a lo up k mem
    have := h.below a lo up
    rw [agree k.index (by omega) (by omega)]
    exact ⟨left, right, same⟩

theorem Forest.join (h : Forest m raw book i n j) (q : Forest m raw book n stop j) :
    Forest m raw book i stop j := by
  refine ⟨Nat.le_trans h.range q.range, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals intro a lo up
  · exact (Nat.lt_or_ge a n).elim (h.index a lo) (fun ge => q.index a ge up)
  · exact (Nat.lt_or_ge a n).elim (fun lt => Nat.le_trans (h.below a lo lt) q.range)
      (fun ge => q.below a ge up)
  · exact (Nat.lt_or_ge a n).elim (h.stop a lo) (fun ge => q.stop a ge up)
  · exact (Nat.lt_or_ge a n).elim (h.shape a lo) (fun ge => q.shape a ge up)
  · exact (Nat.lt_or_ge a n).elim (h.row a lo) (fun ge => q.row a ge up)
  · exact (Nat.lt_or_ge a n).elim (h.kids a lo) (fun ge => q.kids a ge up)

theorem Forest.record (h : Forest m raw book (r.index+1) r.next r.stop)
    (shape : Shape raw r) (row : Row m r)
    (kids : ∀ k ∈ r.kids, r.index < k.index ∧ k.index < r.next ∧ (book k.index).toKid = k) :
    Forest m raw (book.record r) r.index r.next r.stop := by
  have parent : book.record r r.index = r := ite_eq_left rfl
  have later {a : Nat} (lt : r.index < a) : book.record r a = book a :=
    ite_eq_right (Nat.ne_of_gt lt)
  refine ⟨Nat.le_of_lt shape.advance, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals intro a lo up; rcases Nat.eq_or_lt_of_le lo with eq | lt
  all_goals first | subst a; rw [parent] | rw [later lt]
  · exact h.index _ lt up
  · exact Nat.le_refl _
  · exact h.below _ lt up
  · exact Nat.le_refl _
  · exact h.stop _ lt up
  · exact shape
  · exact h.shape _ lt up
  · exact row
  · exact h.row _ lt up
  · intro k mem
    obtain ⟨left, right, same⟩ := kids k mem
    rw [later left]
    exact ⟨left, right, same⟩
  · intro k mem
    obtain ⟨left, right, same⟩ := h.kids _ lt up k mem
    rw [later (Nat.lt_trans lt left)]
    exact ⟨left, right, same⟩

theorem Forest.complete (h : Forest m raw book 1 n j) (top : n ≤ 65537)
    (hi : j ≤ 4194304) (lo : 1 < n) (zero : Sentinel m) : Complete m raw book n := by
  refine ⟨lo, top, zero, h.index, h.below, h.shape, ?_, h.kids⟩
  intro a pos up
  exact (h.row a pos up).stored (Nat.le_trans (h.below a pos up) top)
    (Nat.le_trans (h.stop a pos up) hi) (h.shape a pos up).advance (h.childBounds pos up)

end JobChannel.HTTPS.Agent.ServiceElf.Decode.Doc
