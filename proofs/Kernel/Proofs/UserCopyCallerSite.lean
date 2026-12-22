import Kernel.Proofs.UserCopyCallerHandler
import Kernel.Proofs.UserCopyEntry

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.CopyGuard.Caller
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World Kernel.Proofs.Checked.Execution
set_option autoImplicit false

variable {e : PlatformEnv} {sig : SignalSchedule} {w : InitialWorld}
  {D : Addr → Prop} {i : Fin 16}

theorem trap (h : SlotModel.Trap.Handler w e sig) :
    SlotModel.StackCopy.Certifies (handler i) (Entry i) SlotModel.Trap.Segments w D e sig :=
  certify fun req ready same fr seg => req.trap h ready same fr seg

theorem kernel (h : SlotModel.KernelHandler w e sig) :
    SlotModel.StackCopy.Certifies (handler i) (Entry i) SlotModel.KernelState w D e sig :=
  certify fun req ready same fr state => req.kernel h ready same fr state

end Kernel.Proofs.Direct.CopyGuard.Caller
