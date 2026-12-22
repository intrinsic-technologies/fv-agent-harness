import Kernel.Proofs.ProcessRunInvoke
import Kernel.Proofs.UserImageRunValue
import Kernel.Proofs.UserImageRunBranch
import Kernel.Proofs.UserStateMapped

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.PageTable Kernel.Spec.Elf
open Direct.FsRecovery (Bounded)
open Direct.UserImage (Post acceptable scratch)
open Direct.UserRun (SlotBacked)
open Kernel.Proofs.Direct.UserState (Reads)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {rs : Regs} {p c i : Fin 16} {x y z t : View} {m n : Ram}

theorem tail_reads (diff : p ≠ c) (small : (cwd m p).toNat < 256)
    (bound : Bounded m p) (bp : Addr) (i : Fin 16) :
    Frame (Reads i) m (tailRam m bp p c) := by
  have hi : (cwd (contextRam m p c) p).toNat < 256 := by rw [context_cwd]; exact small
  refine Frame.trans (m' := contextRam m p c) ((context_frame m p c).mono ?_)
    (Frame.trans (m' := filesRam m p c) ((cwd_frame c hi).mono ?_)
      (Frame.trans ((Direct.FsRecovery.Fork.output_frame diff (files_bound c small bound) bp).mono ?_)
        ((published_frame _ c).mono ?_)))
  · intro q h
    have := h.bounds
    unfold outsideContext Window
    constructor <;> omega
  · intro q h
    have := h.bounds
    unfold outsideCwd Window
    refine ⟨?_,?_,?_⟩ <;> omega
  · intro q h
    have := h.bounds
    exact ⟨Direct.FsRecovery.fixed_high c (by omega),by omega⟩
  · intro q h
    have := h.bounds
    unfold Window
    omega

theorem ForkSuccess.reads (h : ForkSuccess rs p c x z) (i : Fin 16) :
    Frame (Reads i) x.ram z.ram := by
  obtain ⟨v,w,bp,r⟩ := h
  rw [r.done.ram]
  refine Frame.trans ((r.child.to_install r.root).mono ?_) (tail_reads r.diff r.small r.bound bp i)
  intro q h
  have := h.bounds
  unfold beforeInstall Window
  refine ⟨?_,?_,?_⟩ <;> omega

theorem result_reads (p i : Fin 16) (m : Ram) (v : Addr) :
    Frame (Reads i) m (memStore m (SysTransition.raxCell p) v) := by
  have addr := SysTransition.rax_nat p
  refine Frame.afterWrite _ _ _ (Frame.refl _) (by omega) ?_
  intro q h lo hi
  have := h.bounds
  omega

theorem ForkScheduled.copy (h : ForkScheduled rs p c x t) :
    ∃ y, Post p c x y ∧ ∀ i, Frame (Reads i) y.ram t.ram := by
  obtain ⟨z,⟨y,post,r⟩,_,mem⟩ := h
  refine ⟨y,post,fun i => ?_⟩
  rw [mem]
  refine Frame.trans (m' := z.ram) ?_ (result_reads p i z.ram z.regs[0])
  rcases r with ⟨_,_,ok⟩ | ⟨_,_,bad⟩
  · exact ok.reads i
  · rw [bad.ram]; exact Frame.refl _

theorem ForkScheduled.peer (h : ForkScheduled rs p c x t) (ne : i ≠ c) :
    Frame (Reads i) x.ram t.ram := by
  obtain ⟨_,post,fr⟩ := h.copy
  exact (post.reads ne).trans (fr i)

theorem ForkScheduled.failed (h : ForkScheduled rs p c x t) (bad : ¬acceptable x.ram p c)
    (i : Fin 16) : Frame (Reads i) x.ram t.ram := by
  obtain ⟨_,post,fr⟩ := h.copy
  refine Frame.trans ((post.failure bad).2.mono ?_) (fr i)
  intro q h
  have := h.bounds
  unfold scratch Window
  omega

theorem ForkScheduled.image (h : ForkScheduled rs p c x t) (ne : p ≠ c)
    (old : UserState.Image x.ram) : UserState.Image t.ram := by
  obtain ⟨_,post,fr⟩ := h.copy
  have im := post.image ne old
  have a := (im.focus p).frame (fr p)
  exact ⟨a.boot,a.devices,fun i => ((im.focus i).frame (fr i)).tree,a.installed⟩

theorem ForkScheduled.clone (h : ForkScheduled rs p c x t) (ne : p ≠ c)
    (old : UserState.Image x.ram) (ok : acceptable x.ram p c) (v : Nat) (u : UInt8) :
    userMappedByte t.ram v u c ↔ userMappedByte x.ram v u p := by
  obtain ⟨_,post,fr⟩ := h.copy
  have focus := (post.image ne old).focus c
  exact (focus.value_frame (fr c)).trans ((post.success ok).2.2.value (old.slots p) v u)

theorem ForkScheduled.values (h : ForkScheduled rs p c x t) (ne : p ≠ c)
    (old : UserState.Image x.ram) (i : Fin 16) (v : Nat) (u : UInt8) :
    userMappedByte t.ram v u i ↔
      (i = c ∧ acceptable x.ram p c ∧ userMappedByte x.ram v u p) ∨
      (¬(i = c ∧ acceptable x.ram p c) ∧ userMappedByte x.ram v u i) := by
  by_cases target : i = c
  · subst i
    by_cases ok : acceptable x.ram p c
    · simpa [ok] using h.clone ne old ok v u
    · simpa [ok] using (old.focus c).value_frame (va := v) (u := u) (h.failed ok c)
  · simpa [target] using (old.focus i).value_frame (va := v) (u := u) (h.peer target)

end Kernel.Proofs.Direct.SlotModel.ProcessRun
