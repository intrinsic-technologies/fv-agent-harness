import Kernel.Proofs.AssemblyExecReap

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.NetRun.DenialVisit
open Assembly.Slice (StrongTick)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c d f : PlatformState} {k j t n l : Nat} {i : Fin 16} {ip : Addr} {o : StepObs}
open RunGuardCold (ParkLocal)
open Assembly.Slice (ExitedStop)
open SlotModel.NetRun.Denial (LiveKept)

theorem ExecFailed.exitPark (v : ExecFailed w e sig b i j a l f)
    (cut : CommitInput w e sig b k i ip j a) (words : ExecReplyWords i a.cpu.external)
    {start : Nat} (at0 : AtCut VisitInvariant w e sig b start l f)
    (origin : ServiceOrigin w e sig b l f) (priorPark : ParkLocal (traceWith e sig b) l f) :
    PhysicalPlan VisitInvariant w e sig b (fun n d =>
      ExitedStop w e sig b k i n d ∧ LiveKept i (traceWith e sig b k).cpu.external d.cpu.external ∧
      ParkLocal (traceWith e sig b) n d ∧ Span e sig (RunService.GuardedCpu w e sig) l f n d ∧
      ∃ t z, ExecOrphan w e sig i l f t z ∧ ExecReturned w e sig i f t z n d)
      l f := by
  have actual := at0.actual
  subst actual
  have hb := at0.boot
  have lifted := origin.guardPlan hb at0.covered at0.balance (at0.extra v.seen).calibrated
    at0.held (v.cleanupPlanS cut).history
    (fun edge hit => hit.checks hb.1 edge)
    (fun _ _ edge hit => (ExecCleanupTickS.visitEffects hb edge hit).update)
  obtain ⟨m,pos,plan⟩ := ProcessExit.bindPositive
    (S := fun n d =>
      ExitedStop w e sig b k i n d ∧ LiveKept i (traceWith e sig b k).cpu.external d.cpu.external ∧
      ParkLocal (traceWith e sig b) n d ∧ Span e sig (RunService.GuardedCpu w e sig) l (traceWith e sig b l) n d ∧
      ∃ t z, ExecOrphan w e sig i l (traceWith e sig b l) t z ∧ ExecReturned w e sig i (traceWith e sig b l) t z n d) lifted.history fun out => by
    obtain ⟨phys,le,typed,_,h⟩ := out
    have next := at0.advanceSeen v.seen phys
    have seen := v.seen
    obtain ⟨q,prior,user⟩ := seen
    have src := ExecCleanupTickS.origin hb.1 typed origin
    have roles := ExecCleanupTickS.rolesSpan hb.1 typed rfl at0.covered v.common.roles
    obtain ⟨cost,pos,tail⟩ := h.returnPark v hb words cut next ⟨q,by omega,user⟩ src roles typed priorPark
    exact ⟨cost,pos,tail.history.weaken fun last =>
      ⟨last.2.2.1.exitOnPhysical v h cut (phys.trans last.1),last.2.2.1.liveKeptFrom v h cut,
        last.2.2.2.2,last.2.2.2.1,_,_,h,last.2.2.1⟩⟩
  exact ⟨_,by omega,plan⟩

end Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
