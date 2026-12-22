import Kernel.Proofs.ProcessParentPlan
import Kernel.Proofs.ProcessParentMemory

namespace Kernel.Proofs.Direct.ProcessParent
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open Kernel.Spec.Statement Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Transport
open ProcessRun (RoleBytes lm field)
open SlotModel.ProcessRun.Orphan
open SlotModel.FaultDispatch.RolesCut (ScanRole span_le)
open SlotModel.Kill (DistinctPids)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000
set_option pp.structureInstances false

variable {e : PlatformEnv} {sig : SignalSchedule} {P Q : Check}
  {s : TraceStates} {k t l n : Nat} {b x y z : PlatformState} {v : Fin 16}
  {code : BitVec 32} {R : Resume.Post}

theorem agree (left : Span e sig P t z k x) (right : Span e sig Q t z k y) : x = y := by
  induction left generalizing y with
  | zero =>
    cases right with
    | zero => rfl
    | snoc path _ _ => have := span_le path; omega
  | snoc path edge _ ih =>
    cases right with
    | zero => have := span_le path; omega
    | snoc pre step _ =>
      have same := ih pre
      cases same
      exact (PlatformStepResult.next.inj (Eq.trans (Eq.symm edge) step)).1

theorem remaining (first : Span e sig P t z k x) (full : Span e sig Q t z l y)
    (le : k ≤ l) : Span e sig Q k x l y := by
  induction full with
  | zero =>
    have eq := Nat.le_antisymm le (span_le first)
    subst k
    have same := agree first (Span.zero (P := Q) _ _)
    subst x
    exact .zero _ _
  | @snoc j a d o pre step hit ih =>
    rcases Nat.lt_or_eq_of_le le with lt | eq
    · refine .snoc ?_ step hit
      apply ih <;> first | assumption | exact Nat.le_of_lt_succ lt
    · subst k
      have same := agree first (pre.snoc step hit)
      subst x
      exact .zero _ _

def Tick : Check := fun _ a c _ => ScanRole a c ∧ a.cpu.CPL = 0

def Through (e : PlatformEnv) (sig : SignalSchedule) (t : Nat) (z : PlatformState)
    (v : Fin 16) := Resume.Plan e sig Tick t z
      (fun _ u => Frame RoleBytes (scan v 16 z.cpu.external) u.cpu.external)

theorem Through.locate (short : Through e sig t z v)
    (pre : Span e sig P t z k (traceWith e sig b k))
    (cov : CoveredPrefix e sig b k) (le : k ≤ l) (user : (traceWith e sig b l).cpu.CPL = 3) :
    ∃ j u, Span e sig Tick t z j u ∧
      Frame RoleBytes (scan v 16 z.cpu.external) u.cpu.external := by
  have bound : ∀ {j u}, Span e sig Tick t z j u → j ≤ l := by
    intro j u path
    apply Classical.byContradiction
    intro long
    have high := Nat.lt_of_not_ge long
    have tail := remaining pre path (by omega)
    have kernel := ((tail.traced rfl cov).2.2 l le high).2
    rw [user] at kernel
    contradiction
  rcases Resume.Plan.until short (k := l+1) (by have := span_le pre; omega) with
    ⟨j,u,path,_,mem⟩ | ⟨u,path⟩
  · exact ⟨j,u,path,mem⟩
  · exact (Nat.not_succ_le_self l (bound path)).elim

theorem Through.activeAt (short : Through e sig t z v)
    (active : live lm z v)
    (pre : Span e sig P t z k (traceWith e sig b k))
    (checks : ∀ {a c j o}, P j a c o → ScanRole a c)
    (cov : CoveredPrefix e sig b k) (le : k ≤ l) (user : (traceWith e sig b l).cpu.CPL = 3)
    {q : Fin 16} (nonzero : parent (traceWith e sig b k).cpu.external q ≠ 0)
    (gone : parent (scan v 16 z.cpu.external) q = 0) :
    live lm (traceWith e sig b k) v := by
  obtain ⟨j,u,path,mem⟩ := short.locate pre cov le user
  rcases Nat.le_total j k with before | after
  · have part := Partial.of_span (remaining path pre before) checks
    exact (nonzero (part.cleared ((parent_frame mem q).trans gone))).elim
  · have part := Partial.of_span (remaining pre path after) (fun h => h.1)
    have stateZ := (frame_live (c := z) (.refl _) v).mp active
    have atEnd : live lm u v := by
      rw [frame_live mem,identity_state (scan_identity v 16 (active_state stateZ).2)]
      exact stateZ
    exact (part.survives v atEnd).1

theorem Through.protect (short : Through e sig t z v) (active : live lm z v)
    (plan : Resume.PlanCost e sig P n t z R)
    (checks : ∀ {a c j o}, P j a c o → ScanRole a c ∧ a.cpu.CPL = 0)
    (kept : ∀ {a c j o}, P j a c o → ChildBirth.Kept a.cpu.external c.cpu.external)
    (finish : ∀ {j c}, R j c → Frame RoleBytes (result z.cpu.external v code) c.cpu.external) :
    Resume.PlanCost e sig (fun j a c o => P j a c o ∧ Safe e sig j a c) n t z R := by
  apply plan.mapAlong
  intro j a c o edge check pre rest
  refine ⟨check,?_⟩
  intro b ha hc cov
  subst a c
  refine ⟨?_,.of_kept (kept check)⟩
  intro l i q lt user alive unique link
  have cv := (edge.actual (b₀ := b) rfl cov).1
  obtain ⟨r,lo,hi,tail,out⟩ := rest.before (b₀ := b) rfl cv lt (by
    intro y obs h
    have kernel := (checks h).2
    rw [user] at kernel
    contradiction)
  have roles : ∀ {a c j o}, P j a c o → ScanRole a c := fun h => (checks h).1
  have last := finish out
  have endLive := alive r (by omega) hi
  have neI := ((survivors last i).mp endLive.1).1
  have neQ := ((survivors last q).mp endLive.2).1
  have step := Partial.step (checks check).1
  rcases step.parents q with zero | same
  · by_cases old : parent (traceWith e sig b j).cpu.external q = 0
    · exact zero.trans old.symm
    have cleared := (Partial.of_span tail roles).cleared zero
    have gone : parent (scan v 16 z.cpu.external) q = 0 :=
      (finish_other_parent _ code (Ne.symm neQ)).symm.trans ((parent_frame last q).symm.trans cleared)
    have prior := Partial.of_span pre roles
    have was := prior.nonzero old
    have here := short.activeAt active pre roles cov (by omega) user old gone
    have victimId := (prior.survives v here).2
    have matchPid : parent z.cpu.external q = pid z.cpu.external v := by
      apply Classical.byContradiction
      intro unequal
      have raw := (frame_live (c := z) (.refl _) v).mp active
      exact old (was.trans ((scan_other (active_state raw).2 unequal 16).symm.trans gone))
    have used (u : Fin 16) (h : live lm (traceWith e sig b j) u) :
        state (traceWith e sig b j).cpu.external u ≠ 0 :=
      (active_state ((frame_live (.refl _) u).mp h)).1
    exact (neI (unique i v (used i (alive j (by omega) (by omega)).1) (used v here)
      (link.symm.trans (was.trans (matchPid.trans victimId.symm))))).elim
  · exact same

end Kernel.Proofs.Direct.ProcessParent
