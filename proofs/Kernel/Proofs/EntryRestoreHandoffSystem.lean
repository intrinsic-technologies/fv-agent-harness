import Kernel.Proofs.SlotModelKernel
import Kernel.Proofs.EntryRestoreRepHandoff
import Kernel.Proofs.KeyWipeBridgeSteps

namespace Kernel.Proofs.Direct.EntryRestore
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions Rep
open SlotModel (DataKept)
open KeyHandoff (WipeCpu)
set_option autoImplicit false
set_option maxHeartbeats 250000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {a c : PlatformState} {i j k : Nat} {o : StepObs} {job : Wipe}

theorem Handoff.wipeFields (h : WipeCpu a.cpu c.cpu) :
    (UserState.System a.cpu → UserState.System c.cpu) ∧ DataKept a c :=
  ⟨h.system,h.ds,h.es,h.fs,h.gs,h.debugctl⟩

end Kernel.Proofs.Direct.EntryRestore
