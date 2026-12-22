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

private theorem lastEdge (p : Here w e sig b (k+1) (traceWith e sig b (k+1))) :
    Edge e sig k (traceWith e sig b k) (traceWith e sig b (k+1)) (obsWith e sig b k) := by
  cases p.inv.1 with
  | snoc before edge _ =>
    have eq := (before.traced (b₀ := b) rfl covered_zero).2.1
    have obs := (edge.actual eq (p.covered.mono (Nat.le_succ k))).2.2
    rw [eq,obs]
    exact edge

private theorem activeBefore (boot : Booted pin w e b)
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

theorem delayedClear (boot : Booted pin w e b) (cov : CoveredPrefix e sig b l)
    (next : ProcessView.Next (traceWith e sig b) i j l)
    (delay : j+1 < l) : FetchClear (traceWith e sig b l) := by
  cases l with
  | zero => omega
  | succ k =>
    have sim := ProcessBoundary.replay (sig := sig) boot
    have chk := sim.covered.mp cov
    have endUser := next.stop
    unfold ProcessView.User at endUser
    rw [sim.state cov] at endUser
    have prev : (Checked.Execution.traceWith e sig b k).cpu.CPL ≠ 3 := by
      intro user
      apply next.away k (by omega) (Nat.lt_succ_self _)
      unfold ProcessView.User
      rw [sim.state (cov.mono (Nat.le_succ k))]
      exact activeBefore boot chk endUser user
    have low : j ≤ k := by omega
    have start := next.start.1
    rw [sim.state (cov.mono (Nat.le_of_lt next.order))] at start
    obtain ⟨d,le,first⟩ := RunIngress.firstUserUpTo (Checked.Execution.traceWith e sig b) k
      ⟨j,low,start⟩
    have fact := ProcessBoundary.family.work.physical.facts boot first le chk
    rw [sim.state cov]
    exact pairedClear (lastEdge (ProcessBoundary.visit boot cov next.stop).1) endUser.1
      (fact.2 prev)

theorem callClear (boot : Booted pin w e b) (cov : CoveredPrefix e sig b l)
    (next : ProcessView.Next (traceWith e sig b) i j l)
    (call : ProcessView.Call pin (traceWith e sig b) i j) : FetchClear (traceWith e sig b l) := by
  apply delayedClear boot cov next
  apply (Nat.eq_or_lt_of_le (show j+1 ≤ l from next.order)).resolve_left
  intro eq
  have kernel := call.2.2.1
  rw [eq] at kernel
  exact absurd (kernel.symm.trans next.stop.1) (by decide)

end Kernel.Proofs.Direct.ProcessSwitch
