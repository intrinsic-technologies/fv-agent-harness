import Kernel.Proofs.ProcessSwitchLast

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessSwitch
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.Assembly Kernel.Proofs.Direct.Assembly.Slice
open NetRun.DenialVisit
open Kernel.Spec.Execution (SignalSchedule)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000
set_option backward.isDefEq.lazyWhnfCore true
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {j k l : Nat} {i : Fin 16}

section
open Kernel.Proofs.Checked.Execution

private theorem birthLastEdge (p : Here w e sig b (k+1) (traceWith e sig b (k+1))) :
    Edge e sig k (traceWith e sig b k) (traceWith e sig b (k+1)) (obsWith e sig b k) := by
  cases p.inv.1 with
  | snoc before edge _ =>
    have eq := (before.traced (b₀ := b) rfl covered_zero).2.1
    have obs := (edge.actual eq (p.covered.mono (Nat.le_succ k))).2.2
    rw [eq,obs]
    exact edge

private theorem birthActiveBefore (boot : Booted pin w e b)
    (cov : CoveredPrefix e sig b (k+1)) (stop : ProcessView.User (traceWith e sig b) (k+1) i)
    (prev : (traceWith e sig b k).cpu.CPL = 3) : ProcessView.User (traceWith e sig b) k i := by
  have early := cov.mono (Nat.le_succ k)
  rcases (ProcessBoundary.family.work.physical.user boot early prev).hit with
    ⟨p,v,src⟩ | ⟨priv,_,_⟩
  · have step : UserRun.Step w e sig b k (traceWith e sig b k) v :=
      (src.user.cpu.stepCases p src.user.system.tables).elim id
        ((src.decodeStack p).mpr (familyDecode p src))
    rcases step.outcome with gap | ⟨y,o,tr⟩
    · exact (cov k (Nat.lt_succ_self _) gap).elim
    obtain ⟨_,atY,obs⟩ := tr.edge.actual p.atIndex p.covered
    subst y o
    have log := tr.userEdge p step.checked src.user.system.device.boundary
    obtain rfl : v = i := Option.some.inj (log.active.symm.trans stop.2)
    exact ⟨prev,src.user.cpu.ready.slot.active⟩
  exact absurd (priv.symm.trans prev) (by decide)

end

open Kernel.Spec.Execution

theorem birthClear {p : Fin 16} (boot : Booted pin w e b) (cov : CoveredPrefix e sig b l)
    (start : ProcessView.User (traceWith e sig b) j p)
    (stop : ProcessView.User (traceWith e sig b) l i)
    (earlier : j < k) (priv : (traceWith e sig b k).cpu.CPL = 0)
    (later : k < l) (away : ProcessView.Away (traceWith e sig b) i k l) :
    FetchClear (traceWith e sig b l) := by
  cases l with
  | zero => omega
  | succ t =>
    have sim := ProcessBoundary.replay (sig := sig) boot
    have chk := sim.covered.mp cov
    have endUser := stop
    unfold ProcessView.User at endUser
    rw [sim.state cov] at endUser
    have prev : (Checked.Execution.traceWith e sig b t).cpu.CPL ≠ 3 := by
      intro user
      rcases Nat.eq_or_lt_of_le (show k ≤ t by omega) with eq | kt
      · subst t
        rw [sim.state (cov.mono (Nat.le_succ k)),user] at priv
        contradiction
      apply away t kt (Nat.lt_succ_self _)
      unfold ProcessView.User
      rw [sim.state (cov.mono (Nat.le_succ t))]
      exact birthActiveBefore boot chk endUser user
    have beginUser := start.1
    rw [sim.state (cov.mono (by omega : j ≤ t+1))] at beginUser
    obtain ⟨d,le,first⟩ := RunIngress.firstUserUpTo (Checked.Execution.traceWith e sig b) t
      ⟨j,by omega,beginUser⟩
    have fact := ProcessBoundary.family.work.physical.facts boot first le chk
    rw [sim.state cov]
    exact pairedClear (birthLastEdge (ProcessBoundary.visit boot cov stop).1) endUser.1 (fact.2 prev)

end Kernel.Proofs.Direct.ProcessSwitch
