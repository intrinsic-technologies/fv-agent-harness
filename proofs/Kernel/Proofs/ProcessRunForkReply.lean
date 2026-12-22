import Kernel.Proofs.ProcessRunImage
import Kernel.Proofs.SysTransitionSchedule

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.Direct.ProcessRun
open Direct.Schedule (stackTF)
open Direct.FsRecovery (Bounded)
open Kernel.Proofs.Direct.SlotModel.SysTransition (AtSchedule Reply raxCell stateCell)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {rs : Regs} {p c : Fin 16} {x y z : View} {m : Ram}

def aboveFork (q : Addr) : Prop := 0x123fef0 ≤ q.toNat

theorem tail_high (diff : p ≠ c) (small : (cwd m p).toNat < 256)
    (bound : Bounded m p) (bp : Addr) :
    Frame aboveFork m (tailRam m bp p c) := by
  have hi : (cwd (contextRam m p c) p).toNat < 256 := by rw [context_cwd]; exact small
  refine Frame.trans (m' := contextRam m p c) ((context_frame m p c).mono ?_)
    (Frame.trans (m' := filesRam m p c) ((cwd_frame c hi).mono ?_)
      (Frame.trans ((Direct.FsRecovery.Fork.output_frame diff (files_bound c small bound) bp).mono ?_)
        ((published_frame _ c).mono ?_)))
  · intro q h
    unfold aboveFork at h
    unfold outsideContext Window
    constructor <;> omega
  · intro q h
    unfold aboveFork at h
    unfold outsideCwd Window
    refine ⟨?_,?_,?_⟩ <;> omega
  · intro q h
    unfold aboveFork at h
    exact ⟨Direct.FsRecovery.fixed_high c (by omega),.inr (by omega)⟩
  · intro q h
    unfold aboveFork at h
    unfold Window
    omega

theorem ForkSuccess.high (h : ForkSuccess rs p c x z) : Frame aboveFork x.ram z.ram := by
  obtain ⟨v,w,bp,r⟩ := h
  rw [r.done.ram]
  refine Frame.trans ((r.child.to_install r.root).mono ?_) (tail_high r.diff r.small r.bound bp)
  intro q h
  unfold aboveFork at h
  unfold beforeInstall Window
  refine ⟨?_,?_,?_⟩ <;> omega

theorem ForkSuccess.other (h : ForkSuccess rs p c x z) (i : Fin 16) (ne : i ≠ c) :
    Frame (Window (0x20d210 + 912*i.val) 776) x.ram z.ram := by
  obtain ⟨v,w,bp,r⟩ := h
  rw [r.done.ram]
  refine Frame.trans ((r.child.to_install r.root).mono ?_) (tail_other r.diff r.small r.bound bp i ne)
  have neq : i.val ≠ c.val := fun e => ne (Fin.ext e)
  intro q h
  unfold Window at h
  unfold beforeInstall Window
  refine ⟨?_,?_,?_⟩ <;> omega

theorem ForkImageResult.stack (h : ForkImageResult rs p c x z) :
    Frame (Window 0x123fef0 96) x.ram z.ram := by
  obtain ⟨v,g,⟨_,_,r⟩ | ⟨_,_,r⟩⟩ := h
  · exact (image_stack g).trans (r.high.mono fun _ h => h.1)
  · rw [r.ram]
    exact image_stack g

theorem ForkImageResult.other (h : ForkImageResult rs p c x z) (i : Fin 16) (ne : i ≠ c) :
    Frame (Window (0x20d210 + 912*i.val) 776) x.ram z.ram := by
  obtain ⟨v,g,r⟩ := h
  have fr : Frame (Window (0x20d210 + 912*i.val) 776) x.ram v.ram := by
    refine (g.other_proc ne).mono ?_
    intro q h
    unfold Window at *
    omega
  rcases r with ⟨_,_,r⟩ | ⟨_,_,r⟩
  · exact fr.trans (r.other i ne)
  · rw [r.ram]
    exact fr

theorem ForkImageResult.runnable (h : ForkImageResult rs p c x z) (diff : p ≠ c)
    (ready : memLoad x.ram (fieldAddr p 688) 32 = 1) :
    memLoad z.ram (stateCell p) 32 = 1 := by
  rw [SysTransition.state_field]
  refine ((h.other p diff).load ?_).trans ready
  unfold Inside Window
  rw [field_nat p (by decide)]
  exact ⟨by omega,by omega,fun _ _ _ => by constructor <;> omega⟩

theorem pid_nonblocking (v : BitVec 32) : v.setWidth 64 ≠ KernelObjects.Dispatch.kBlock := by
  rw [Ne,addr_eq]
  simp only [BitVec.toNat_setWidth]
  change ¬ v.toNat % 2^64 = 0x4000000000000000
  have := v.isLt
  rw [Nat.mod_eq_of_lt (by omega : v.toNat < 2^64)]
  omega

theorem ForkImageResult.nonblocking (h : ForkImageResult rs p c x z) :
    z.regs[0] ≠ KernelObjects.Dispatch.kBlock := by
  obtain ⟨v,which,r⟩ := h.reply
  rw [r.ax]
  rcases which with e | e
  · rw [e]; exact pid_nonblocking _
  · rw [e]; decide

theorem ForkImageResult.resume (h : ForkImageResult rs p c x z) (diff : p ≠ c)
    (bx : rs[3] = stackTF) (r15 : rs[15] = Schedule.stride p)
    (ret : memLoad x.ram 0x123ff48 64 = 0x2070b2)
    (ready : memLoad x.ram (fieldAddr p 688) 32 = 1) :
    Cert 14 z (fun t => AtSchedule t ∧ t.ram = memStore z.ram (raxCell p) z.regs[0]) := by
  obtain ⟨_,_,r⟩ := h.reply
  have reply : Reply p z := ⟨r.pc,r.sp,r.bx.trans bx,r.r15.trans r15⟩
  apply reply.nonblocking _ (h.runnable diff ready) h.nonblocking
  refine (h.stack.load ?_).trans ret
  exact ⟨by decide,by decide,fun _ l u => by unfold Window; simp only [BitVec.reduceToNat] at l u; omega⟩

def ForkScheduled (rs : Regs) (p c : Fin 16) (x t : View) :=
  ∃ z, ForkImageResult rs p c x z ∧ AtSchedule t ∧ t.ram = memStore z.ram (raxCell p) z.regs[0]

end Kernel.Proofs.Direct.SlotModel.ProcessRun
