import Kernel.Proofs.NicExecGuardRoles
import Kernel.Proofs.RegistryPCMixed

namespace Kernel.Proofs.Registry.PC
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

registry_mixed NicExec.guardRestore
end Kernel.Proofs.Registry.PC

namespace Kernel.Proofs.Direct.NicExec
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b₀ b c : PlatformState} {i j : Nat} {x : View} {r : Regs} {on : Bool}

theorem checkedOne {Q : View → Prop} (cert : GuardCert 1 x Q)
    (off : x.pc ≠ KernelLinkMap.pinned.execCloexecPc) :
    Registry.PC.Guard 1 x Q := by
  cases cert with
  | issue site ip g safe cont =>
    refine .issue ⟨site,fun eq => off (ip.trans eq)⟩ ip g safe ?_
    intro sample
    cases cont sample with
    | done h => exact .done h

end Kernel.Proofs.Direct.NicExec
