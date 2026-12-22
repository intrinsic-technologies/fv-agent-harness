import Harness.Proofs.ProcessWire
import Kernel.Spec.Guarantees.ProcessView.Images

set_option autoImplicit false
set_option maxHeartbeats 600000
namespace Harness.Proofs.ProcessWire

open Harness.Spec.Headline JobChannel.HTTPS.Agent
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView

variable {r : KernelRun} {t j l d : Nat} {a : Send}

def NoBell (r : KernelRun) (j l : Nat) : Prop :=
  ∀ d, j ≤ d → d < l → Tx.txDoorbellWrites (r.obs d) = []

def Bell (r : KernelRun) (j l : Nat) : Prop :=
  ∃ d, j < d ∧ d < l ∧ Tx.txDoorbellWrites (r.obs d) ≠ []

theorem NoBell.same (h : NoBell r j l) (le : j ≤ l) : submissions r l = submissions r j := by
  induction le with
  | refl => rfl
  | @step k le ih =>
    have prior := ih (fun i lo hi => h i lo (by omega))
    unfold submissions prefixEvents at *
    rw [List.range_succ,List.flatMap_append,List.flatMap_singleton,h k le (by omega),
      List.map_nil,List.append_nil,prior]

theorem bellStep (ok : FramesFromService r t) (lt : d < t)
    (ring : Tx.txDoorbellWrites (r.obs d) ≠ []) :
    ∃ a, Posted r t a ∧ a.doorbell = d ∧
      submissions r (d+1) = submissions r d ++ [a.frame] := by
  obtain ⟨e,es,eq⟩ := List.exists_cons_of_ne_nil ring
  have pub := (ok.2 d lt).2 e (by rw [eq]; exact List.mem_cons_self)
  obtain ⟨one,_,_,_,_,_,_,i,req,size,first,_,data⟩ := pub
  refine ⟨⟨i,d,Transport.submitted (r.state d) e.value.toNat⟩,
    ⟨lt,req,ring,first,size,data⟩,rfl,?_⟩
  unfold submissions prefixEvents
  rw [List.range_succ,List.flatMap_append,List.flatMap_singleton,one]
  rfl

theorem Posted.in_gap (p : Posted r t a) (start : User r.state j 0)
    (gap : Away r.state 0 j l) (lo : j ≤ a.doorbell) (hi : a.doorbell < l) :
    a.issue = j := by
  obtain ⟨before,entered,_,_,inside⟩ := p.request
  rcases Nat.lt_trichotomy a.issue j with lt | eq | gt
  · have conflict := (inside j lt lo).1
    exact False.elim ((by decide : (3 : Int) ≠ 0) (start.1.symm.trans conflict))
  · exact eq
  · exact False.elim (gap a.issue gt (by omega) ⟨entered.1,entered.2.1⟩)

theorem submissionGap (ok : FramesFromService r t) (start : User r.state j 0)
    (gap : Away r.state 0 j l) (ord : j ≤ l) (bound : l ≤ t) :
    (¬ Bell r j l ∧ submissions r l = submissions r j) ∨
    (Bell r j l ∧ ∃ a, Posted r l a ∧ a.issue = j ∧
      submissions r l = submissions r j ++ [a.frame]) := by
  by_cases quiet : NoBell r j l
  · exact .inl ⟨fun ⟨i,h,g,b⟩ => b (quiet i (by omega) g),quiet.same ord⟩
  have someBell : ∃ i, j ≤ i ∧ i < l ∧ Tx.txDoorbellWrites (r.obs i) ≠ [] := by
    apply Classical.byContradiction
    intro none
    apply quiet
    intro i low high
    exact Classical.byContradiction fun b => none ⟨i,low,high,b⟩
  obtain ⟨i,lo,hi,bell⟩ := someBell
  obtain ⟨a,p,atI,step⟩ := bellStep ok (by omega : i < t) bell
  have issue := p.in_gap start gap (by omega) (by omega)
  have earlier : j < i := by have := p.request.1; omega
  have before : NoBell r j i := fun u h g => p.first u (by omega) (by omega)
  have after : NoBell r (i+1) l := by
    intro v hv vl
    apply Classical.byContradiction
    intro b
    obtain ⟨a',p',atV,_⟩ := bellStep ok (by omega : v < t) b
    have next := p'.in_gap start gap (by omega) (by omega)
    exact bell (p'.first i (by omega) (by omega))
  refine .inr ⟨⟨i,earlier,hi,bell⟩,a,{p with before := by omega},issue,?_⟩
  rw [after.same hi,step,before.same lo]

end Harness.Proofs.ProcessWire
