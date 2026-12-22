import Kernel.Proofs.SysCallTxCompleteFront

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.NetRun.TxComplete
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k : Nat}
  {b c : PlatformState} {y z : View}

theorem atPoll (rc : HighCert.Ready w e c) (kc : KernelState c) (poll : Poll z y)
    (my : Matches y (view c)) : At w e z 0x209610 c :=
  ⟨rc,kc,my.pc.trans poll.pc,by rw [my.regs]; exact poll.sp,by rw [my.regs]; exact poll.bp,
    by rw [my.regs]; exact poll.bx,by rw [my.regs]; exact poll.r12,by rw [my.regs]; exact poll.r15,
    (poll.frame.mono fun _ hp => hp.2).trans (my.mem.mono fun _ hp => hp.1)⟩

end Kernel.Proofs.Direct.SlotModel.NetRun.TxComplete
