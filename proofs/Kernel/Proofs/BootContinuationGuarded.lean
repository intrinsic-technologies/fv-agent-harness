import Kernel.Proofs.BootContinuationNic
import Kernel.Proofs.BootContinuationScheduled

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open scoped X86.Machine.Hardware

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 880000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i : Nat}
  {b c model : PlatformState} {o : StepObs} {r : Regs}

theorem NicExec.Guarded.modelReplay (h : NicExec.Guarded w e sig i b c o) :
    BootPair.ModelReplay w e sig i b :=
  h.1.modelReplay

theorem FlowCert.Guarded.modelReplay (h : FlowCert.Guarded w e sig i b c o) :
    BootPair.ModelReplay w e sig i b :=
  h.1.modelReplay

end Kernel.Proofs.Direct
