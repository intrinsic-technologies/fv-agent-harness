import Kernel.Proofs.ScheduleRunResourceCleanup
import Kernel.Proofs.ScheduleRunRoundDrive

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.ProcessKill
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {l s r : Nat}
  {d u f : PlatformState} {i : Fin 16}

theorem tailChecked (tail : Span e sig (SysTransition.History.Step w e sig) s u r f) :
    Span e sig (SlotModel.KernelChecked w e sig) s u r f :=
  SysTransition.RequestStep.path (SysTransition.History.Step.path tail)

theorem victimTableFrame (path : Span e sig (FaultDispatch.CleanupStep w e sig) l d s u)
    (tail : Span e sig (SysTransition.History.Step w e sig) s u r f) : UserRun.TableFrame d f :=
  (FaultDispatch.CleanupStep.tables path).trans (UserRun.TableFrame.block (tailChecked tail))

theorem victimIoDma (hw : valid w) (io : SlotModel.DwordCompare.Write.Resources d.cpu.external)
    (dma : FlowCert.DmaBacked d.cpu.external)
    (path : Span e sig (FaultDispatch.CleanupStep w e sig) l d s u)
    (tail : Span e sig (SysTransition.History.Step w e sig) s u r f) :
    SlotModel.DwordCompare.Write.Resources f.cpu.external ∧ FlowCert.DmaBacked f.cpu.external :=
  let mid := SlotModel.Schedule.resourceCleanup hw io dma path
  SlotModel.Schedule.resourceKernel hw mid.1 mid.2 (tailChecked tail)

theorem victimConditions (old : UserRun.Conditions w sig l d) (sel : SlotModel.Selected w e i f)
    (mx : FxState.ValidMXCSR d.cpu.MXCSR → FxState.ValidMXCSR u.cpu.MXCSR)
    (tail : Span e sig (SysTransition.History.Step w e sig) s u r f) (later : s < r)
    (tables : UserRun.TableFrame d f) : UserRun.Conditions w sig r f := by
  refine ⟨⟨sel.ready.present,sel.ready.precise⟩,⟨?_,?_,?_⟩,
    SlotModel.Schedule.prior_of_scan (tailChecked tail) later,tables.gdt old.gdt⟩
  · rw [sel.kernel.ss]; rfl
  · rw [sel.kernel.ss]; rfl
  · rw [SysTransition.History.Step.mxcsrEq tail]
    exact mx old.mxcsr

end Kernel.Proofs.Direct.SlotModel.ProcessKill
