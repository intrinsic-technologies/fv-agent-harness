import Kernel.Proofs.NicBarRxRing
import Kernel.Proofs.RunServiceCommandAt

namespace Kernel.Proofs.Direct.RunService
open X86.Machine Kernel.Spec Kernel.Proofs.Checked.Ena Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {e : PlatformEnv} {sig : SignalSchedule} {w : InitialWorld}
  {b x : PlatformState} {k h n : Nat} {Q : View → Prop}
  {live : List RxCompletion} {c : RxCompletion}
  {D : Addr → Prop} {J : Addr → UInt8 → Prop}

abbrev SqWrite (p : Addr) (_v : UInt8) := NicBar.RxRing p

theorem sqWrite_away (p : Addr) (v : UInt8) (hit : SqWrite p v) : ¬ AqRegion p := by
  change 0x1606000 ≤ p.toNat ∧ p.toNat < 0x1607000 at hit
  unfold AqRegion
  omega

end Kernel.Proofs.Direct.RunService
