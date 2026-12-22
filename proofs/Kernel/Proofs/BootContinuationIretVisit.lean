import Kernel.Proofs.BootContinuationProgress

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.BootPair
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 320000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {model b : PlatformState} {k : Nat} {i : Fin 16} {m : Ram} {x : View}
  {ip usp f : Addr} {Z Y : Resume.Post}

theorem NextVisit.weaken (h : NextVisit w e sig Y k b)
    (map : ∀ {j c}, Y j c → Z j c) : NextVisit w e sig Z k b := by
  refine ⟨h.1,?_⟩
  rcases h.2 with gap | ⟨c,o,edge,plan⟩
  · exact .inl gap
  · exact .inr ⟨c,o,edge,plan.weaken fun post => ⟨post.1,map post.2⟩⟩

end Kernel.Proofs.Direct.BootPair
