import Kernel.Proofs.UserStateRead
import Kernel.Proofs.ProcessRunFrame
import Kernel.Proofs.UserImageRunFinish

namespace Kernel.Proofs.Direct.UserImage
open X86.Machine Kernel.Spec.Layout Kernel.Spec.Platform
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {s d t : Fin 16} {x y : View} {p : Addr}

theorem Post.reads (h : Post s d x y) (ne : t ≠ d) : Frame (UserState.Reads t) x.ram y.ram := by
  refine h.frame.mono ?_
  intro q hq
  have bounds := hq.bounds
  refine ⟨by unfold scratch Window; omega,?_,?_,?_⟩
  · exact fun leaf => hq.visible (.inr ⟨d,ne.symm,(leaf_pages d q leaf).bounds⟩)
  · exact fun slot => hq.visible (.inl (.inr (.inr (.inr ⟨d,ne.symm,slot⟩))))
  · unfold Window
    rw [counter_nat]
    omega

theorem Post.image (h : Post s d x y) (ne : s ≠ d) (old : UserState.Image x.ram) :
    UserState.Image y.ram := by
  have parent := (old.focus s).frame (h.reads ne)
  refine ⟨parent.boot,parent.devices,fun t => ?_,parent.installed⟩
  by_cases eq : t = d
  · subst t
    rcases h.result with ⟨_,_,_,clone⟩ | ⟨_,_,same⟩
    · exact clone.tree
    · apply (old.slots d).frame (same.mono ?_)
      intro q hq
      have := UserState.pages_area d q hq
      unfold BootPT.area at this
      unfold scratch Window
      omega
  · exact ((old.focus t).frame (h.reads eq)).tree

theorem Post.low (h : Post s d x y) (hi : p.toNat < 0x1a00000) (stack : ¬scratch p)
    (away : ¬Window (counter d).toNat 8 p) : peek y.ram p = peek x.ram p := by
  have intact := unchanged_low (p := p) d (by unfold scratch Window at stack; omega) hi
  exact h.frame p ⟨stack,intact.2.1,intact.2.2,away⟩

theorem Post.layout (h : Post s d x y) (old : UserMap.LayoutWords x.ram) :
    UserMap.LayoutWords y.ram := by
  apply old.frame
  intro q hq
  unfold UserMap.layoutArea Window at hq
  exact h.low (by omega) (by unfold scratch Window; omega)
    (by unfold Window; rw [counter_nat]; omega)

theorem Post.proc (h : Post s d x y) (i : Fin 16) (hp : Window (0x20d210 + 912*i.val) 912 p)
    (away : i = d → ¬Window (0x20d210 + 912*i.val + 760) 8 p) :
    peek y.ram p = peek x.ram p := by
  unfold Window at hp
  apply h.low (by omega) (by unfold scratch Window; omega)
  rw [counter_nat]
  by_cases eq : i = d
  · exact eq ▸ away eq
  · unfold Window
    omega

theorem Post.roles (h : Post s d x y) : Frame ProcessRun.RoleBytes x.ram y.ram := by
  rintro q ⟨i,hi⟩
  unfold Window at hi
  exact h.proc i (by unfold Window; omega) (by unfold Window; omega)

theorem Post.other_proc (h : Post s d x y) (ne : t ≠ d) :
    Frame (Window (0x20d210 + 912*t.val) 912) x.ram y.ram :=
  fun _ hp => h.proc t hp fun eq => False.elim (ne eq)

end Kernel.Proofs.Direct.UserImage
