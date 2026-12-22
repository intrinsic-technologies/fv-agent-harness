import Kernel.Proofs.PrepParamsLengthState

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.PrepParams
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.World Kernel.Spec.Platform
open Kernel.Spec.GrubBoot Kernel.Spec.Layout
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {w : InitialWorld} {l : Loader} {e : PlatformEnv} {x y : View}

theorem Post.off (h : Post w l e x y) :
    Frame (Kernel.Proofs.Direct.Outside 0x1220000 0x1240000) x.ram y.ram := by
  apply h.writes.kept.mono
  intro p hp
  unfold Kernel.Proofs.Direct.Outside at hp
  unfold Outside
  omega

theorem Post.above (h : Post w l e x y) :
    Frame (fun p => 0x123ff20 ≤ p.toNat) x.ram y.ram := by
  apply h.writes.kept.mono
  intro p hp
  exact ⟨.inr (Nat.le_trans (by decide : 0x123fef0 ≤ 0x123ff20) hp),.inr hp⟩

end Kernel.Proofs.Direct.PrepParams
