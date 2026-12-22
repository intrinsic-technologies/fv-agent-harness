import Kernel.Proofs.ProcessRunSuccess
import Kernel.Proofs.UserImageRunSlot
import Kernel.Proofs.UserImageRunPost

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.Direct.ProcessRun
open Direct.UserImage (Post noMem acceptable journal scratch counter_nat)
open Direct.FsRecovery (Bounded)
open Direct.LoaderBoundary (PidBound)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {rs : Regs} {p c : Fin 16} {x y z : View}

structure ForkImageInput (rs : Regs) (p c : Fin 16) (x : View) : Prop where
  call : Direct.UserImage.Caller p c x
  regs : ForkLocals rs p c x.regs
  saved : ForkSaved rs x.ram
  pre : InheritSource x.ram p c
  valid : FxState.ValidSlot x.ram p
  pid : PidBound x.ram
  space : ¬pidFull x.ram
  fds : Bounded x.ram p
  small : (cwd x.ram p).toNat < 256

def ForkImageResult (rs : Regs) (p c : Fin 16) (x z : View) : Prop :=
  ∃ y, Post p c x y ∧
    ((acceptable x.ram p c ∧ y.regs[0] = 0 ∧ ForkSuccess rs p c y z) ∨
      (¬acceptable x.ram p c ∧ y.regs[0] = noMem ∧ ForkReturn rs y.ram noMem z))

theorem image_locals (h : Post p c x y) (a : ForkLocals rs p c x.regs) :
    ForkLocals rs p c y.regs :=
  ⟨h.bx.trans a.parent,h.r12.trans a.idx,h.r13.trans a.r13,h.r14.trans a.slot,h.r15.trans a.child⟩

theorem image_stack (h : Post p c x y) :
    Frame (Window 0x123fef0 96) x.ram y.ram := by
  intro q hq
  unfold Window at hq
  exact h.low (by omega) (by unfold scratch Window; omega)
    (by unfold Window; rw [counter_nat]; omega)

theorem image_saved (h : Post p c x y) (a : ForkSaved rs x.ram) : ForkSaved rs y.ram := by
  apply a.frame
  apply (image_stack h).mono
  intro q hq
  unfold Window at *
  omega

theorem image_counter (h : Post p c x y) : Frame (Window 0x20d1f4 4) x.ram y.ram := by
  intro q hq
  unfold Window at hq
  exact h.low (by omega) (by unfold scratch Window; omega)
    (by unfold Window; rw [counter_nat]; omega)

theorem image_pid (h : Post p c x y) :
    memLoad y.ram 0x20d1f4 32 = memLoad x.ram 0x20d1f4 32 :=
  (image_counter h).load ⟨by decide,by decide,fun _ l u => ⟨l,u⟩⟩

theorem image_valid (h : Post p c x y) (ne : p ≠ c) (a : FxState.ValidSlot x.ram p) :
    FxState.ValidSlot y.ram p := by
  apply a.frame
  refine (h.other_proc ne).mono ?_
  intro q hq
  unfold FxState.Save.region Window at hq
  rw [FxState.slot_nat] at hq
  unfold Window
  omega

theorem image_cwd (h : Post p c x y) (ne : p ≠ c) : cwd y.ram p = cwd x.ram p := by
  apply (h.other_proc ne).load
  unfold Inside Window
  rw [field_nat p (by decide)]
  exact ⟨by omega,by omega,fun _ _ _ => by constructor <;> omega⟩

theorem image_fds (h : Post p c x y) (ne : p ≠ c) : Frame (fdBytes p) x.ram y.ram := by
  refine (h.other_proc ne).mono ?_
  intro q hq
  unfold fdBytes Window at hq
  unfold Window
  omega

theorem ForkImageInput.rejected (a : ForkImageInput rs p c x) (h : Post p c x y)
    (bad : ¬acceptable x.ram p c) : Cert 8 y (ForkImageResult rs p c x) := by
  have err : y.regs[0] = noMem := h.result.elim (fun f => (bad f.1).elim) (fun f => f.2.1)
  have cert := fork_image_error h.pc h.sp (h.r13.trans a.regs.r13) (image_saved h a.saved)
    (by rw [err]; decide)
  rw [err] at cert
  exact cert.weaken fun _ done => ⟨y,h,.inr ⟨bad,err,done⟩⟩

theorem ForkImageResult.reply (h : ForkImageResult rs p c x z) :
    ∃ v, (v = (memLoad x.ram 0x20d1f4 32).setWidth 64 ∨ v = noMem) ∧
      ForkReturn rs z.ram v z := by
  obtain ⟨y,g,⟨_,_,r⟩ | ⟨_,_,r⟩⟩ := h
  · exact ⟨_,.inl (congrArg (BitVec.setWidth 64) (image_pid g)),r.returned⟩
  · exact ⟨_,.inr rfl,r.ram.symm ▸ r⟩

end Kernel.Proofs.Direct.SlotModel.ProcessRun
