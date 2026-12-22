import Kernel.Proofs.DmaRunQuiet
import Kernel.Proofs.HighCertPublic

namespace Kernel.Proofs.Direct.RunService
open X86.Machine Kernel.Spec Kernel.Proofs.Checked.Ena Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {e : PlatformEnv} {sig : SignalSchedule} {w : InitialWorld}
  {b x y : PlatformState} {k j h n : Nat} {Q : View → Prop}
  {live : List RxCompletion} {c : RxCompletion}
  {D : Addr → Prop} {J : Addr → UInt8 → Prop}

theorem input_protects (hw : valid w) (input : ∀ p v, J p v → DmaRun.InputByte p) :
    HighCert.Protects w J := by
  intro p v hit fixed
  exact fixed_disjoint hw p fixed (input p v hit).nic

end Kernel.Proofs.Direct.RunService
