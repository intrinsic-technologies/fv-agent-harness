import Kernel.Proofs.Effects

namespace Kernel.Proofs.Direct.Schedule
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k : Nat}
  {a b c : PlatformState} {i : Fin 16} {x : View} {pc ret : Addr}

theorem fx_table_input {p : Addr} (hp : BootPT.area p) : Inputs p := by
  grind [Direct.Inputs]

end Kernel.Proofs.Direct.Schedule
