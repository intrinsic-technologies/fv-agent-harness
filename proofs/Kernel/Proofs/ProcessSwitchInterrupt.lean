import Kernel.Proofs.ProcessSwitchBoundary
import Kernel.Proofs.ProcessSwitchClear

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessSwitch
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.Assembly Kernel.Proofs.Direct.Assembly.Slice
open NetRun.DenialVisit
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
set_option backward.isDefEq.lazyWhnfCore true
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {k l : Nat} {i : Fin 16}

theorem interrupted (boot : Booted pin w e b) (cov : CoveredPrefix e sig b l)
    (next : ProcessView.Next (traceWith e sig b) i k l)
    (delay : k+1 < l) (miss : ¬ ProcessView.Call pin (traceWith e sig b) i k) :
    l = k+2 ∧ ∃ o r, RunNmi.UserRoundTrip i w e sig k
      (traceWith e sig b k) (traceWith e sig b (k+1)) (traceWith e sig b l) o r := by
  have sim : Refinement.Match e sig b := ProcessBoundary.replay boot
  have pre := cov.mono (Nat.le_of_lt next.order)
  have after := cov.mono next.order
  obtain ⟨p,src⟩ := ProcessBoundary.visit boot pre next.start
  have step : UserRun.Step w e sig b k (Checked.Execution.traceWith e sig b k) i :=
    (src.user.cpu.stepCases p src.user.system.tables).elim id
      ((src.decodeStack p).mpr (familyDecode p src))
  rcases step.outcome with gap | ⟨y,o,tr⟩
  · exact (sim.covered.mp after k (Nat.lt_succ_self _) gap).elim
  obtain ⟨_,atY,obs⟩ := tr.edge.actual p.atIndex p.covered
  subst y o
  rcases tr.route with (cpu | fault | ⟨_,_,issue⟩) | ⟨z,r,irq⟩
  · refine (next.away (k+1) (Nat.lt_succ_self _) delay ?_).elim
    unfold ProcessView.User
    rw [sim.state after]
    exact ⟨cpu.ready.slot.user.cpl,cpu.ready.slot.active⟩
  · have log := tr.userEdge p step.checked src.user.system.device.boundary
    have mid := hereNext p tr.edge log.run log.control (.trap src.user p.atIndex tr fault)
    have trap : ProcessBoundary.Fault w e sig b k i :=
      ⟨ProcessBoundary.family.entry mid src log,fault⟩
    have dst := (ProcessBoundary.visit boot cov next.stop).2
    obtain ⟨t,lo,hi,dead⟩ := faultDead trap next.order dst.user.cpu.ready.slot.user.cpl
    exact (dead (nextLive boot cov next t (Nat.le_of_lt lo) hi)).elim
  · refine (miss ?_).elim
    unfold ProcessView.Call Transport.entered
    rw [sim.state pre,sim.state after]
    exact (src.user.issuedAt p tr issue).start.origin.entered
  · obtain ⟨_,_,_,back,_⟩ := irq.trip.actual p.atIndex p.covered
    have atZ := (sim.state (cov.mono delay)).trans back
    have again : ProcessView.User (traceWith e sig b) (k+2) i := by
      unfold ProcessView.User
      rw [atZ]
      exact ⟨irq.post.slot.user.cpl,irq.post.slot.active⟩
    have upper := Nat.le_of_not_lt (fun lt => next.away (k+2) (by omega) lt again)
    have eq : l = k+2 := by omega
    refine ⟨eq,Checked.Execution.obsWith e sig b k,r,?_⟩
    rw [eq,atZ,sim.state pre,sim.state after]
    exact irq

theorem interruptClear (boot : Booted pin w e b) (cov : CoveredPrefix e sig b l)
    (next : ProcessView.Next (traceWith e sig b) i k l)
    (delay : k+1 < l) (miss : ¬ ProcessView.Call pin (traceWith e sig b) i k)
    (ordinary : (traceWith e sig b k).cpu.Repeat_String_Operation = false ∧
      (traceWith e sig b k).cpu.Event_Blocked.MOVSS_BLOCKING = false) :
    FetchClear (traceWith e sig b l) ∧
      (traceWith e sig b l).cpu.RFLAGS = (traceWith e sig b k).cpu.RFLAGS := by
  obtain ⟨_,_,_,trip⟩ := interrupted boot cov next delay miss
  exact nmiClear trip ordinary

end Kernel.Proofs.Direct.ProcessSwitch
