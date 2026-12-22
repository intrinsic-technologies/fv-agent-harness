import Harness.Proofs.ServiceDecodePureTable
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2200000

namespace JobChannel.HTTPS.Agent.ServiceElf.Decode.Doc.Pure
open _root_.JobChannel.Harness
open _root_.JobChannel.Harness.Tools (ws)
variable {raw key xs tail : Bytes} {book book' : Archive} {i j a n k stop limit : Nat}
  {r : Kid} {f : Parent} {fs : List Parent} {ks : List Kid} {o : Atom.Output} {again : Resume}

theorem Range.empty : Range raw book i i := by
  constructor <;> intro a lo hi <;> omega

theorem Range.move (h : Range raw book i n)
    (agree : ∀ l, i ≤ l → l < n → book' l = book l) : Range raw book' i n := by
  constructor
  all_goals intro l lo hi; rw [agree l lo hi]
  · exact h.index _ lo hi
  · exact h.below _ lo hi
  · exact h.shape _ lo hi
  · intro x mem
    obtain ⟨l₁,l₂,same⟩ := h.kids l lo hi x mem
    have := h.below l lo hi
    rw [agree x.index (by omega) (by omega)]
    exact ⟨l₁,l₂,same⟩

theorem Range.join (h : Range raw book i n) (q : Range raw book n k) (le : n ≤ k) :
    Range raw book i k := by
  constructor
  all_goals intro a lo up
  · exact (Nat.lt_or_ge a n).elim (h.index a lo) (fun ge => q.index a ge up)
  · exact (Nat.lt_or_ge a n).elim (fun lt => Nat.le_trans (h.below a lo lt) le)
      (fun ge => q.below a ge up)
  · exact (Nat.lt_or_ge a n).elim (h.shape a lo) (fun ge => q.shape a ge up)
  · exact (Nat.lt_or_ge a n).elim (h.kids a lo) (fun ge => q.kids a ge up)

theorem Range.record {node : Node} (h : Range raw book (node.index+1) node.next)
    (shape : Shape raw node)
    (kids : ∀ k ∈ node.kids, node.index < k.index ∧ k.index < node.next ∧
      (book k.index).toKid = k) :
    Range raw (book.record node) node.index node.next := by
  have parent : book.record node node.index = node := ite_eq_left rfl
  have later {a : Nat} (lt : node.index < a) : book.record node a = book a :=
    ite_eq_right (Nat.ne_of_gt lt)
  have below := h.move (book' := book.record node) (fun _ lt _ => later lt)
  constructor
  all_goals intro a lo up; rcases Nat.eq_or_lt_of_le lo with eq | lt
  all_goals try subst a; rw [parent]
  · exact below.index a lt up
  · exact Nat.le_refl _
  · exact below.below a lt up
  · exact shape
  · exact below.shape a lt up
  · intro q mem
    obtain ⟨l₁,l₂,same⟩ := kids q mem
    rw [later l₁]
    exact ⟨l₁,l₂,same⟩
  · exact below.kids a lt up

end JobChannel.HTTPS.Agent.ServiceElf.Decode.Doc.Pure
