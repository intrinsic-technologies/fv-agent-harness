import Kernel.Proofs.RunServiceReplace
import Kernel.Proofs.HighCertSelected

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunService
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Proofs.Checked.Ena
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y z : PlatformState} {k j l : Nat} {o : StepObs} {i : Fin 16}
  {next : Addr} {off : Nat} {src : BitVec 3}
  {D : Addr → Prop} {J : Addr → UInt8 → Prop} {Q : View → Prop}

theorem ReplaceStep.descriptors (s : ReplaceStep w e sig k x y o) : UserRun.TableFrame x y := by
  rcases s with h | irq | ⟨_,_,_,slot⟩
  · exact h.kernel.descriptors
  · exact .kernel (.inl irq)
  · exact slot.frame.mono fun _ hp => Descriptors.Area.off_nic hp slot.before.live.world

theorem ReplaceStep.prior (s : ReplaceStep w e sig k x y o) : UserRun.Prior sig (k+1) y := by
  rcases s with h | irq | ⟨_,_,_,slot⟩
  · exact h.prior
  · exact .kernel (.inl irq)
  · obtain ⟨_,issue,rfl,_⟩ := slot.bus
    exact .fixed slot.clear issue.fixed

end Kernel.Proofs.Direct.RunService
