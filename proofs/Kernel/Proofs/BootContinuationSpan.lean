import Kernel.Proofs.BootContinuationHighTrace

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.BootPair
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {w : InitialWorld} {s : GrubBoot.State} {source tail : PlatformEnv}
  {start model b c : PlatformState} {sig : SignalSchedule} {i j k n : Nat}
  {o : StepObs} {P : Check} {Z : Resume.Post}

structure Through (w : InitialWorld) (s : GrubBoot.State) (source tail : PlatformEnv)
    (start model : PlatformState) (sig : SignalSchedule) (n : Nat) : Prop where
  context : ∀ k ≤ n, Context w s source tail start model sig (fun _ _ _ => True) k
    (traceWith source sig start k) (traceWith tail sig model k)
  effects : ∀ k < n, Effects w source tail start model sig k
  replay : ∀ k < n, ModelReplay w tail sig k (traceWith tail sig model k)

namespace Through

end Through

end Kernel.Proofs.Direct.BootPair
