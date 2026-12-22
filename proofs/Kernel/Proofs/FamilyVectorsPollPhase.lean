import Kernel.Proofs.RegistryPCSpan
import Kernel.Proofs.Effects

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k : Nat}
  {b : PlatformState} {y : View}

theorem phase_skip {a : PlatformState} (h : a.cpu.RIP = 0x2096b2) : Registry.PC.skip a := by
  unfold Registry.PC.skip
  rw [h]
  decide

end Kernel.Proofs.Direct.SlotModel.SysTransition
