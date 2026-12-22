import Kernel.Proofs.LoaderBoundaryHigh
import Kernel.Proofs.BootContinuationHighTrace

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.LoaderBoundary
open X86 X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i n m : Nat}
  {b c model : PlatformState} {o : StepObs} {J : Addr → UInt8 → Prop}
  {Q R : View → Prop} {S : Resume.Post}

theorem Mixed.replay (h : Mixed J w e sig i b c o) (hm : restricted w b.cpu.external) :
    BootPair.ModelReplay w e sig i b ∧ restricted w c.cpu.external := by
  rcases h with low | high
  · exact ⟨low.modelReplay,hm.frame (low.tracked.frame.mono fun _ hp => .inr (.inr hp))⟩
  · exact ⟨high.modelReplay hm,high.retain hm⟩

end Kernel.Proofs.Direct.LoaderBoundary
