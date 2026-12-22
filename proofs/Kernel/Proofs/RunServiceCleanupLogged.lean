import Kernel.Proofs.RunServiceCleanup
import Kernel.Proofs.ScheduleRunVisitRecord

namespace Kernel.Proofs.Direct
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y z d : PlatformState} {k l n m t : Nat} {o : StepObs} {i : Fin 16} {ret : Addr}

namespace RunService
open SlotModel (KernelChecked)

theorem FlagSkip.ofSafe (safe : NicExec.SafeJournal (storesAt e (raiseSignal (sig k) x))) :
    FlagSkip e sig k x y o :=
  (RunMac.Skip.ofWindows safe).flag

theorem FlagSkip.ofRecord (r : Schedule.Record e sig k x y o) : FlagSkip e sig k x y o :=
  .ofSafe r.safe

end RunService

namespace Assembly.Device
open RunService (Registration GuardedCpu DriverWord FlagSkip)
open SlotModel (KernelChecked)
open SlotModel.FaultDispatch (CleanupStep)

variable [Kernel.Proofs.NetworkConfig]

theorem rejectLogged {u : PlatformState} {code : BitVec 32} (a : Device w e sig b k x)
    (hb : Booted pin w e b) (cov : CoveredPrefix e sig b k) (reg : Registration e sig b k x)
    (exit : Span e sig (Schedule.Logged e sig (KernelChecked w e sig)) k x l y)
    (exitFrame : Frame DriverWord x.cpu.external y.cpu.external)
    (path : Span e sig (fun r p q obs => CleanupStep w e sig r p q obs ∧
      FlagSkip e sig r p q obs) l y t z)
    (entry : SlotModel.ProcessRun.OrphanEntry w e i 0x123ff00 ret y z)
    (scan : Span e sig (fun r p q obs => KernelChecked w e sig r p q obs ∧
      FlagSkip e sig r p q obs) t z n u)
    (tail : Span e sig (Schedule.Logged e sig (KernelChecked w e sig)) n u m d)
    (mem : Frame Direct.Inputs (SlotModel.ProcessRun.Orphan.result z.cpu.external i code)
      u.cpu.external)
    (pop : Frame Direct.Inputs u.cpu.external d.cpu.external) :
    Device w e sig b m d ∧ Registration e sig b m d :=
  a.rejectCleanup hb cov reg
    (exit.map fun _ _ _ _ _ hit => ⟨hit.1.1,.ofRecord hit.1.2⟩) exitFrame path entry scan
    (tail.map fun _ _ _ _ _ hit => ⟨hit.1.1,.ofRecord hit.1.2⟩) mem pop

end Assembly.Device
end Kernel.Proofs.Direct
