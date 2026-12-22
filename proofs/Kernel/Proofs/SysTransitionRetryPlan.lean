import Kernel.Proofs.SysTransitionRetry
import Kernel.Proofs.SlotModelTrapSelected

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Proofs.Direct.Schedule (procAddr)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {k : Nat} {b : PlatformState} {i active : Fin 16} {sp : Addr} {x y z v : View}

structure AtRetry (i : Fin 16) (sp : Addr) (x y : View) : Prop extends Caller i 0x20858a y where
  stackAddr : sp = 0x123fec8 ∨ sp = 0x123fea8
  spAt : y.regs[4] = sp
  keep : KeepsRegs [4,7] x.regs y.regs
  frame : Frame (fun p => Inputs p ∧ ¬Window sp.toNat 8 p) x.ram y.ram
  words : ∀ j, j < 22 → saved y (512+8*j) = procWord i x.ram j

theorem RetryCaller.actual (a : RetryCaller i sp x y) (m : Matches y z) : AtRetry i sp x z := by
  refine ⟨⟨m.pc.trans a.pc,by rw [m.regs,a.proc],by rw [m.regs]; exact a.lo,
    by rw [m.regs]; exact a.hi,?_,a.low⟩,a.stack,by rw [m.regs,a.spAt],?_,?_,?_⟩
  · rw [m.regs,m.mem.load (n := 64) a.top,a.word]
  · rw [m.regs]; exact a.keep
  · exact (a.frame.mono fun _ hp => hp.2).trans (m.mem.mono fun _ hp => hp.1)
  · intro j small
    unfold saved
    rw [m.regs,m.mem.load (n := 64) (a.field (off := 512+8*j) (by omega))]
    exact a.savedAt j small

theorem AtRetry.nr (h : AtRetry i sp x y) : number y = procWord i x.ram 14 :=
  h.words 14 (by decide)

theorem AtRetry.guards (h : AtRetry i sp x y) : Frame GuardBytes x.ram y.ram := by
  apply h.frame.mono
  intro p hp
  refine ⟨hp.input,?_⟩
  rcases hp with hp | ⟨u,hp⟩ <;> rcases h.stackAddr with rfl | rfl <;>
    unfold Window at * <;> simp only [BitVec.reduceToNat] <;> omega

def RetryStack (sp p : Addr) := sp.toNat+8 ≤ p.toNat ∧ p.toNat < 0x1240000

def RetrySaves (x y : View) :=
  ∀ j : Nat, ∀ hj : j < 32, j ∈ [3,5,12,13,14,15] → y.regs[j] = x.regs[j]

theorem RetryStack.input {p : Addr} (a : sp = 0x123fec8 ∨ sp = 0x123fea8)
    (h : RetryStack sp p) : Inputs p := by
  apply Workspace.input
  apply Or.inr
  apply Or.inl
  refine ⟨?_,h.2⟩
  rcases a with rfl | rfl <;> unfold RetryStack at h <;>
    simp only [BitVec.reduceToNat] at h <;> omega

structure AtRetryHandler (i : Fin 16) (sp : Addr) (x z : View) : Prop where
  pc : z.pc = handler (procWord i x.ram 14).toNat
  proc : z.regs[7] = procAddr i
  first : z.regs[6] = procWord i x.ram 9
  second : z.regs[2] = procWord i x.ram 10
  third : z.regs[1] = procWord i x.ram 11
  spAt : z.regs[4] = sp
  ret : memLoad z.ram sp 64 = 0x20858a
  keep : RetrySaves x z
  stack : Frame (RetryStack sp) x.ram z.ram
  guards : Frame GuardBytes x.ram z.ram

theorem AtRetry.handlerAt (a : AtRetry i sp x y) (h : Handler y (number y).toNat 0x20858a z)
    (m : Matches z v) : AtRetryHandler i sp x v := by
  obtain ⟨p,di,si,dx,_,top,_⟩ := h.args 0
  have st : z.regs[4] = sp := top.trans a.spAt
  have fr : Frame (fun p => ¬Window (sp-8).toNat 8 p) y.ram z.ram := by
    rw [h.mem,pushed,a.spAt]
    refine Frame.afterWrite _ _ _ (Frame.refl _) ?_ (fun _ hp lo hi => hp ⟨lo,hi⟩)
    rcases a.stackAddr with rfl | rfl <;> decide
  have rd : Inside Inputs sp 8 := a.spAt ▸ a.top
  refine ⟨m.pc.trans (h.pc.trans (by rw [a.nr])),?_,?_,?_,?_,by rw [m.regs,st],?_,?_,?_,?_⟩
  · rw [m.regs]; exact p.trans a.proc
  · rw [m.regs]; exact di.trans (a.words 9 (by decide))
  · rw [m.regs]; exact si.trans (a.words 10 (by decide))
  · rw [m.regs]; exact dx.trans (a.words 11 (by decide))
  · rw [m.mem.load (n := 64) rd,← st,h.word]
  · intro j hj saved
    rw [m.regs]
    simp at saved
    exact (h.keep j hj (by simp; omega)).trans (a.keep j hj (by simp; omega))
  · refine (a.frame.mono ?_).trans ((fr.mono ?_).trans (m.mem.mono fun _ hp => hp.input a.stackAddr))
    · intro q hp
      exact ⟨hp.input a.stackAddr,fun hit => Nat.not_lt_of_ge hp.1 hit.2⟩
    · intro q hp
      rcases a.stackAddr with rfl | rfl <;> unfold Window <;> unfold RetryStack at hp <;>
        simp only [BitVec.reduceToNat,BitVec.reduceSub] at * <;> omega
  · refine a.guards.trans ((fr.mono ?_).trans (m.mem.mono fun _ hp => hp.input))
    rintro q (hq | ⟨u,hq⟩) <;> rcases a.stackAddr with rfl | rfl <;>
      unfold Window at * <;> simp only [BitVec.reduceSub,BitVec.reduceToNat] <;> omega

structure RetryReturned (sp : Addr) (x v : View) : Prop where
  pc : v.pc = 0x20858a
  rsp : v.regs[4] = sp + 8
  keep : RetrySaves x v
  stack : Frame (RetryStack sp) x.ram v.ram

theorem AtRetryHandler.returned (a : AtRetryHandler i sp x z)
    (pc : v.pc = 0x20858a) (rsp : v.regs[4] = sp + 8)
    (keep : RetrySaves z v) (frame : Frame (RetryStack sp) z.ram v.ram) :
    RetryReturned sp x v :=
  ⟨pc,rsp,fun j hj h => (keep j hj h).trans (a.keep j hj h),a.stack.trans frame⟩

end Kernel.Proofs.Direct.SlotModel.SysTransition
