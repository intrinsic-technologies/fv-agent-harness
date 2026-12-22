import Kernel.Proofs.ProcessRunRoot
import Kernel.Proofs.ProcessRunChild

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.Direct.ProcessRun
open Direct.UserMap (layoutArea LayoutWords)
open Direct.LoaderBoundary (PidBound)
open Direct.FsRecovery (Bounded)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {rs : Regs} {p c : Fin 16} {m n : Ram} {x y z t : View} {bp : Addr}

def beforeInstall (c : Fin 16) (q : Addr) :=
  ¬ Window (0x20d210 + 912*c.val) 724 q ∧ ¬ Window 0x20d1f4 4 q ∧ ¬ Window 0x123fee0 16 q

theorem ForkChild.layout (a : ForkChild rs p c x y) (l : LayoutWords x.ram) :
    LayoutWords y.ram := by
  apply l.frame
  refine a.frame.mono ?_
  intro q h
  unfold layoutArea Window at h
  unfold childOutside Window
  refine ⟨?_,?_,?_⟩ <;> omega

theorem RootReady.frame (b : RootReady rs p c y z) : Frame (outsideRoot c) y.ram z.ram :=
  b.ram.symm ▸ root_frame _ _ _

theorem RootReady.roles (b : RootReady rs p c y z) : Frame RoleBytes y.ram z.ram := by
  refine b.frame.mono ?_
  rintro q ⟨i,h⟩
  unfold Window at h
  unfold outsideRoot Window
  by_cases same : i.val = c.val <;> constructor <;> omega

theorem RootReady.saved (b : RootReady rs p c y z) (s : ForkSaved rs y.ram) :
    ForkSaved rs z.ram := by
  apply s.frame
  refine b.frame.mono ?_
  intro q h
  unfold Window at h
  unfold outsideRoot Window
  constructor <;> omega

theorem ForkChild.to_install (a : ForkChild rs p c x y) (b : RootReady rs p c y z) :
    Frame (beforeInstall c) x.ram z.ram := by
  refine (a.frame.mono ?_).trans (b.frame.mono ?_)
  · intro q h
    unfold beforeInstall Window at h
    unfold childOutside Window
    exact ⟨by omega,h.2⟩
  · intro q h
    unfold beforeInstall Window at h
    unfold outsideRoot Window
    exact ⟨by omega,h.2.2⟩

theorem install_fds (f : Frame (beforeInstall c) m n) (i : Fin 16) : Frame (fdBytes i) m n := by
  refine f.mono ?_
  intro q h
  unfold fdBytes Window at h
  unfold beforeInstall Window
  by_cases same : i.val = c.val <;> refine ⟨?_,?_,?_⟩ <;> omega

theorem install_cwd (f : Frame (beforeInstall c) m n) (i : Fin 16) : cwd n i = cwd m i := by
  apply f.load
  unfold Inside beforeInstall Window
  rw [field_nat i (by decide)]
  refine ⟨by omega,by omega,?_⟩
  intro q lo hi
  by_cases same : i.val = c.val <;> refine ⟨?_,?_,?_⟩ <;> omega

structure ForkStages (rs : Regs) (p c : Fin 16) (x y z : View) (bp : Addr) (t : View) : Prop where
  child : ForkChild rs p c x y
  root : RootReady rs p c y z
  diff : p ≠ c
  small : (cwd z.ram p).toNat < 256
  bound : Bounded z.ram p
  done : ForkReturn rs (tailRam z.ram bp p c) ((memLoad x.ram 0x20d1f4 32).setWidth 64) t

def ForkSuccess (rs : Regs) (p c : Fin 16) (x t : View) : Prop :=
  ∃ y z bp, ForkStages rs p c x y z bp t

theorem ForkChild.finish (a : ForkChild rs p c x y) (diff : p ≠ c)
    (layout : LayoutWords x.ram) (bound : Bounded x.ram p) (small : (cwd x.ram p).toNat < 256) :
    Cert (9 + tailCost x.ram p) y (ForkSuccess rs p c x) := by
  apply Cert.bind (fork_root a.pc a.sp a.regs (a.layout layout))
  intro z b
  have fr := a.to_install b
  have hi : (cwd z.ram p).toNat < 256 := by rw [install_cwd fr]; exact small
  have fds := install_fds fr p
  have ds := descriptors_stable fds bound
  have cert := fork_tail b.pc b.sp b.regs b.ax hi diff ds (a.prepared.frame b.roles) (b.saved a.saved)
  have cost : tailCost z.ram p = tailCost x.ram p := by unfold tailCost; rw [fd_cost_frame fds]
  rw [cost] at cert
  apply cert.weaken
  rintro t ⟨bp,done⟩
  exact ⟨y,z,bp,a,b,diff,hi,ds,done⟩

theorem ForkSuccess.returned (h : ForkSuccess rs p c x t) :
    ForkReturn rs t.ram ((memLoad x.ram 0x20d1f4 32).setWidth 64) t := by
  obtain ⟨y,z,bp,r⟩ := h
  exact r.done.ram.symm ▸ r.done

end Kernel.Proofs.Direct.SlotModel.ProcessRun
