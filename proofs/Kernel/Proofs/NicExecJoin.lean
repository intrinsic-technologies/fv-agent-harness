import Kernel.Proofs.NicExecStack
import Kernel.Proofs.NicExecLive
import Kernel.Proofs.RoleLoaderImage

namespace Kernel.Proofs.Direct.NicExec
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open scoped X86.Runtime.Syntax X86.Machine.Hardware

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1700000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
variable {b c : PlatformState} {i : Nat} {r : Regs} {p : Addr}

theorem roleStable (hw : valid w) (a : RoleLoader.Area p) : Resume.StableByte w p := by
  unfold RoleLoader.Area at a
  constructor
  · rw [InterruptFrame.inside]
    omega
  · intro hit
    have nic := nicAsyncDmaMemory_subset_nicMemory hw.1.nicMmioBaseValid hit
    unfold NicMemory at nic
    rw [nic_addr hw] at nic
    change (0x1600000 ≤ p.toNat ∧ p.toNat < 0x1a00000) ∨
      (0xa8000000 ≤ p.toNat ∧ p.toNat < 0xa8002000) at nic
    omega

end Kernel.Proofs.Direct.NicExec
