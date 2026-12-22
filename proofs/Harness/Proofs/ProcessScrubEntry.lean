import Kernel.Proofs.ProcessBoundary
import Kernel.Proofs.SlotModelNetwork
import Kernel.Proofs.TrapLandingMemory
import Harness.Proofs.FamilyChoice

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option backward.isDefEq.lazyWhnfCore true

namespace Harness.Proofs.ProcessScrub
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs Kernel.Proofs.Direct Kernel.Proofs.Direct.Assembly Kernel.Proofs.Direct.Assembly.Slice

theorem departureFrameOrFault {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b : PlatformState} {i : Nat} (boot : Booted pin w e b)
    (cov : CoveredPrefix e sig b (i+1))
    (start : ProcessView.User (traceWith e sig b) i 0)
    (left : ¬ ProcessView.User (traceWith e sig b) (i+1) 0) :
    Frame (c6iMetalLayout.slotRange 0).contains
        (traceWith e sig b i).cpu.external (traceWith e sig b (i+1)).cpu.external ∨
      (¬ ProcessView.Call pin (traceWith e sig b) 0 i ∧ ProcessBoundary.Fault w e sig b i 0) := by
  have sim : Refinement.Match e sig b := ProcessBoundary.replay boot
  have pre := cov.mono (Nat.le_succ i)
  obtain ⟨p,src⟩ := ProcessBoundary.visit boot pre start
  have step : UserRun.Step w e sig b i (Checked.Execution.traceWith e sig b i) 0 :=
    (src.user.cpu.stepCases p src.user.system.tables).elim id
      ((src.decodeStack p).mpr (familyDecode p src))
  rcases step.outcome with gap | ⟨y,o,tr⟩
  · exact (sim.covered.mp cov i (Nat.lt_succ_self _) gap).elim
  obtain ⟨_,atY,obs⟩ := tr.edge.actual p.atIndex p.covered
  subst y o
  rcases tr.route with (running | fault | ⟨n,ip,issued⟩) | ⟨z,ev,irq⟩
  · apply False.elim
    apply left
    unfold ProcessView.User
    rw [sim.state cov]
    exact ⟨running.ready.slot.user.cpl,running.ready.slot.active⟩
  · have log := tr.userEdge p step.checked src.user.system.device.boundary
    have mid := hereNext p tr.edge log.run log.control (.trap src.user p.atIndex tr fault)
    refine .inr ⟨?_,ProcessBoundary.family.entry mid src log,fault⟩
    intro call
    obtain ⟨v,hv,rip,_⟩ := fault.trap.target
    have target := call.2.2.2.1
    rw [sim.state cov] at target
    exact RunGuardCold.idt_ne_lstar _ (rip.symm.trans target)
  · apply Or.inl
    rw [sim.state cov,sim.state pre,issued.result]
    exact SlotModel.SysTransition.callSlot boot.1 src.user.cpu.conditions.precise e (sig i) n ip 0
  · apply Or.inl
    rw [sim.state cov,sim.state pre]
    intro x region
    have inSlot : SlotModel.TrapLanding.TablesOrSlot x := .inr ⟨0,region⟩
    exact irq.arrival.stable x (inSlot.stable irq.arrival.world)

end Harness.Proofs.ProcessScrub
