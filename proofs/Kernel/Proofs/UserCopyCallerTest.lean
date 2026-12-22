import Kernel.Spec.Execution

namespace Kernel.Proofs.Direct.CopyGuard.Caller
open Kernel.Spec.Platform Kernel.Spec.Execution
set_option autoImplicit false

abbrev Test := PlatformEnv → SignalSchedule → Nat → PlatformState → Prop

end Kernel.Proofs.Direct.CopyGuard.Caller
