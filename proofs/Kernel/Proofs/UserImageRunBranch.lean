import Kernel.Proofs.UserImageRunFinish

namespace Kernel.Proofs.Direct.UserImage
open X86.Machine Kernel.Spec.Platform
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {s d : Fin 16} {x y : View} {m r : Ram}

theorem acceptable_frame (d : Fin 16) (f : Frame (SlotInit.pages s) m r)
    (eq : mapped r s = mapped m s) : acceptable r s d ↔ acceptable m s d := by
  unfold acceptable tooMany
  rw [eq]
  exact and_congr_right fun _ =>
    ⟨fun fit => fit.frame fun p hp => (f p hp).symm,fun fit => fit.frame f⟩

theorem Post.success (h : Post s d x y) (ok : acceptable x.ram s d) :
    y.regs[0] = 0 ∧ WordAt y.ram (counter d) (mapped x.ram s) ∧ Cloned s d x.ram y.ram := by
  rcases h.result with ⟨_,yes⟩ | ⟨bad,_⟩
  · exact yes
  · exact False.elim (bad ok)

theorem Post.failure (h : Post s d x y) (bad : ¬acceptable x.ram s d) :
    y.regs[0] = noMem ∧ Frame (fun p => ¬scratch p) x.ram y.ram := by
  rcases h.result with ⟨ok,_⟩ | ⟨_,fail⟩
  · exact False.elim (bad ok)
  · exact fail

end Kernel.Proofs.Direct.UserImage
