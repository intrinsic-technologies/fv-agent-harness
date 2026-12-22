import Kernel.Proofs.FsSyscallPipe2Replied

namespace Kernel.Proofs.Direct.RunGuardCold.Fresh
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Assembly (Here)
open Assembly.Slice (LaterUser UserResources)
open SlotModel.SysTransition (IssuedCall)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {k n : Nat} {i : Fin 16} {ip : Addr}

theorem Pipe2Rax.notBlock {v : Addr} (h : Pipe2Rax v) : v ≠ KernelObjects.Dispatch.kBlock := by
  rcases h with h | h | h | h <;> rw [h] <;> decide

end Kernel.Proofs.Direct.RunGuardCold.Fresh
