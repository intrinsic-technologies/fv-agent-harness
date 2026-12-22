import Kernel.Proofs.DwordCompareWriteVisit
import Kernel.Proofs.ScheduleRunVisitRecord
import Kernel.Proofs.SysTransitionReturnRecord
import Kernel.Proofs.RunServiceOrdinary

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.Schedule
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.Schedule
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {k l : Nat} {x y : PlatformState}

theorem resourceChange {u : Fin 16} (hw : valid w) (env : EnvValid c6iMetalLayout e)
    (res : DwordCompare.Write.Resources x.cpu.external) (dma : FlowCert.DmaBacked x.cpu.external)
    (path : Span e sig (Logged e sig (ChangeDetail w e sig u)) k x l y) :
    DwordCompare.Write.Resources y.cpu.external ∧ FlowCert.DmaBacked y.cpu.external := by
  apply (Logged.span path).fold (fun _ a =>
    DwordCompare.Write.Resources a.cpu.external ∧ FlowCert.DmaBacked a.cpu.external) ⟨res,dma⟩
  intro _ _ _ _ old edge step
  exact ⟨old.1.change hw env step,RunService.replay_aperture edge (step.check.replays env) old.2⟩

theorem resourceFresh (hw : valid w) (_env : EnvValid c6iMetalLayout e)
    (res : DwordCompare.Write.Resources x.cpu.external) (dma : FlowCert.DmaBacked x.cpu.external)
    (path : Span e sig (Logged e sig (FreshStep w e sig)) k x l y) :
    DwordCompare.Write.Resources y.cpu.external ∧ FlowCert.DmaBacked y.cpu.external := by
  have steps : Span e sig (Direct.Schedule.UserReturn.CheckedReturn w e sig) k x l y :=
    (Logged.span path).map fun _ _ _ _ _ step => step.checked
  exact ⟨res.iret hw steps,steps.fold (fun _ a => FlowCert.DmaBacked a.cpu.external) dma
    (fun _ _ _ _ old edge step => RunService.replay_aperture edge step.replays old)⟩

theorem resourceScan (hw : valid w) (_env : EnvValid c6iMetalLayout e)
    (res : DwordCompare.Write.Resources x.cpu.external) (dma : FlowCert.DmaBacked x.cpu.external)
    (path : Span e sig (Logged e sig (KernelChecked w e sig)) k x l y) :
    DwordCompare.Write.Resources y.cpu.external ∧ FlowCert.DmaBacked y.cpu.external := by
  have steps := Logged.span path
  exact ⟨res.span hw steps,steps.fold (fun _ a => FlowCert.DmaBacked a.cpu.external) dma
    (fun _ _ _ _ old edge step => RunService.replay_aperture edge step.replays old)⟩

theorem resourceFast {i : Fin 16} {f : Addr} (hw : valid w) (_env : EnvValid c6iMetalLayout e)
    (res : DwordCompare.Write.Resources x.cpu.external) (dma : FlowCert.DmaBacked x.cpu.external)
    (path : Span e sig (SysTransition.ExitRecord w e sig i f) k x l y) :
    DwordCompare.Write.Resources y.cpu.external ∧ FlowCert.DmaBacked y.cpu.external := by
  have steps := SysTransition.ExitRecord.path path
  exact ⟨res.sysret hw steps,steps.fold (fun _ a => FlowCert.DmaBacked a.cpu.external) dma
    (fun _ _ _ _ old edge step => RunService.replay_aperture edge step.replays old)⟩

end Kernel.Proofs.Direct.SlotModel.Schedule
