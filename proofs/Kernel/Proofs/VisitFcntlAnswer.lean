import Kernel.Proofs.FsSyscallAltered

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NetRun.DenialVisit.FcntlRow
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.Assembly Kernel.Proofs.Direct.Assembly.Slice
open SlotModel.SysTransition (IssuedCall)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

def Answered (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState)
    (j : Nat) (i : Fin 16) (ip : Addr) : Resume.Post := fun l d =>
  ∃ r, RunGuardCold.Altered.Post w e sig b j i ip r 1 l d ∧ UserResources w d ∧
    Frame ProcessRun.RoleBytes (traceWith e sig b j).cpu.external d.cpu.external ∧
    ∀ v, v ≠ i → Frame (SlotModel.Schedule.HeldBytes v)
      (traceWith e sig b j).cpu.external d.cpu.external

end Kernel.Proofs.Direct.NetRun.DenialVisit.FcntlRow
