import Harness.Spec.Headline.Wire
import Harness.Proofs.FamilyChoice

set_option autoImplicit false
namespace Harness.Proofs.Headline

open Harness.Spec.Headline JobChannel.HTTPS.Agent
open JobChannel.Direct (counted distance triangle)
open JobChannel.Padded.Online (gap)

theorem assembleFrom_cons {transport : TransportStreams} {cursor : TcpCursor}
    {f : ByteArray} {fs : List ByteArray} :
    assembleFrom transport cursor (trafficPattern (f :: fs)) = some (f :: fs) ↔
      ∃ next, assembleFrame transport cursor (frameLayout f) = some (next, f) ∧
        assembleFrom transport next (trafficPattern fs) = some fs := by
  change (do
    let (next, frame) ← assembleFrame transport cursor (frameLayout f)
    let tail ← assembleFrom transport next (trafficPattern fs)
    pure (frame :: tail)) = some (f :: fs) ↔ _
  constructor
  · intro ok
    obtain ⟨⟨next,head⟩,one,rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨tail,more,eq⟩ := Option.bind_eq_some_iff.mp rest
    change some (head :: tail) = some (f :: fs) at eq
    obtain ⟨rfl,rfl⟩ := List.cons.inj (Option.some.inj eq)
    exact ⟨next,one,more⟩
  · rintro ⟨next,one,more⟩
    exact Option.bind_eq_some_iff.mpr ⟨(next, f),one,
      Option.bind_eq_some_iff.mpr ⟨fs,more,rfl⟩⟩

theorem assembleFrom_prefix {transport : TransportStreams} {cursor : TcpCursor}
    {sent published : List ByteArray} (pre : sent <+: published)
    (ok : assembleFrom transport cursor (trafficPattern published) = some published) :
    assembleFrom transport cursor (trafficPattern sent) = some sent := by
  obtain ⟨more,rfl⟩ := pre
  induction sent generalizing cursor with
  | nil => rfl
  | cons f fs ih =>
    obtain ⟨next,one,rest⟩ := assembleFrom_cons.mp
      (show assembleFrom transport cursor (trafficPattern (f :: (fs ++ more))) =
        some (f :: (fs ++ more)) from ok)
    exact assembleFrom_cons.mpr ⟨next,one,ih rest⟩

theorem assemble_prefix {transport : TransportStreams} {sent published : List ByteArray}
    (pre : sent <+: published)
    (ok : assemble (trafficPattern published) transport = some published) :
    assemble (trafficPattern sent) transport = some sent :=
  assembleFrom_prefix (cursor := {}) pre ok

theorem wireFromTls_of_empty {r : KernelRun} {t : Nat} (silent : wire r t = []) :
    WireFromTls r t := by
  rw [WireFromTls, silent]
  rfl

theorem wirePrivacy {ρ : Type} (coins : List ρ) (left right : ρ → KernelRun) (t : Nat)
    (real : ∀ z ∈ coins, WireFromTls (left z) t ∧ WireFromTls (right z) t) :
    WirePrivacy coins left right t := by
  intro sim test
  let live (runs : ρ → KernelRun) := fun z => test (wire (runs z) t)
  let ideal (runs : ρ → KernelRun) := fun z =>
    let pattern := trafficPattern (wire (runs z) t)
    transportTest test pattern (sim z pattern)
  have cost (runs : ρ → KernelRun) (h : ∀ z ∈ coins, WireFromTls (runs z) t) :
      distance coins (live runs) (ideal runs) = tlsCost coins sim (transportTest test) runs t := by
    let observed := fun z => transportTest test (trafficPattern (wire (runs z) t))
      (transportAt (runs z) t)
    have same : coins.filter (live runs) = coins.filter observed := by
      apply List.filter_congr
      intro z hz
      have recovered := h z hz
      unfold WireFromTls at recovered
      simp only [live, observed, transportTest, recovered, Option.getD_some]
    change distance coins (live runs) (ideal runs) = distance coins observed (ideal runs)
    unfold distance counted
    rw [same]
  have middle : distance coins (ideal left) (ideal right) ≤ patternDifferences coins left right t := by
    apply JobChannel.Direct.switch
    intro z
    by_cases eq : trafficPattern (wire (left z) t) = trafficPattern (wire (right z) t)
    · left
      simp only [ideal, eq]
    · exact .inr (decide_eq_true eq)
  have bound : distance coins (live left) (live right) ≤
      distance coins (live left) (ideal left) + distance coins (live right) (ideal right) +
        patternDifferences coins left right t := by
    have a := triangle coins (live left) (ideal left) (live right)
    have b := triangle coins (ideal left) (ideal right) (live right)
    unfold distance gap at a b middle ⊢
    omega
  rw [cost left (fun z hz => (real z hz).1), cost right (fun z hz => (real z hz).2)] at bound
  refine ⟨bound, ?_⟩
  intro matched
  have none : patternDifferences coins left right t = 0 := by
    unfold patternDifferences counted
    suffices h : (coins.filter fun z => decide
        (trafficPattern (wire (left z) t) ≠ trafficPattern (wire (right z) t))) = [] by
      rw [h, List.length_nil]
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro z mem
    obtain ⟨inList, ne⟩ := List.mem_filter.mp mem
    exact of_decide_eq_true ne (matched z inList)
  rw [none, Nat.add_zero] at bound
  exact bound

end Harness.Proofs.Headline
