import Kernel.Proofs.HighCopyIngressNetRxAnswerTick
import Kernel.Proofs.SysCallAdminXAq
import Kernel.Proofs.SysCallAdminXBell
import Kernel.Proofs.SysCallAdminXPoll
import Kernel.Proofs.SysCallAdminRun

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.NetRow
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Proofs.Checked.Ena
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c d : PlatformState} {i j k : Nat} {o : StepObs}

theorem AqBellTick.answer (s : AqBellTick w e sig i a c o) (hw : valid w) :
    RxAnswerTick sig i a c o := by
  have step : RunService.ReplaceStep w e sig i a c o := .inr s.kernel
  exact ⟨rxAnswerFiles (s.frame hw) s.source.1,step.descriptors,s.mxcsr,fun _ => step.prior⟩

end Kernel.Proofs.Direct.SlotModel.NetRow
