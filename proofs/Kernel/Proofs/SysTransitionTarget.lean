import Kernel.Proofs.SysTransitionLanding
import Kernel.Proofs.SysTransitionCall
import Kernel.Proofs.SysTransitionRequest

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open Kernel.Proofs.Direct.Schedule
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {i : Fin 16} {x y z u v : View}

structure Target (i : Fin 16) (u v : View) : Prop where
  pc : v.pc = 0x208280
  sp : v.regs[4] = 0x123ff18
  arg : v.regs[7] = procAddr i
  bx : v.regs[3] = stackTF
  proc : v.regs[14] = procAddr i
  stride : v.regs[15] = Schedule.stride i
  mem : v.ram = memStore u.ram 0x123ff18 0x200cae#64

theorem call_target (h : SavingCall i y z) (c : Saved i z u) : Cert 3 u (Target i u) := by
  have arg := (c.keep 14 (by decide) (by decide)).trans h.proc
  have bx := (c.keep 3 (by decide) (by decide)).trans h.bx
  have stride := (c.keep 15 (by decide) (by decide)).trans h.stride
  apply Cert.atPc c.pc
  slot_step ip200ca6 with [arg]
  refine Cert.call ip200ca9 0x200a20 0x200cae (by decide +kernel) rfl (by decide) rfl ?_ ?_
  all_goals try direct_normalize
  · slot_guard [c.sp]
  refine Cert.jump ip200a20 0x208280 (by decide +kernel) (by decide) rfl ?_
  apply Cert.done
  refine ⟨rfl,?_,?_,?_,?_,?_,?_⟩
  · simp [c.sp]
  · simp
  · simp [bx]
  · simp [arg]
  · simp [stride]
  · simp [c.sp]

theorem Target.caller (h : Target i u v) : Caller i 0x200cae v := by
  refine ⟨h.pc,h.arg,?_,?_,?_,by decide⟩
  · rw [h.sp]; decide
  · rw [h.sp]; decide
  · rw [h.sp,h.mem]; exact word64_at _ _ _

theorem Target.saved (h : Target i u v) (a : AtDispatch x y)
    (b : SavingCall i y z) (c : Saved i z u) (j : Nat) (small : j < 22) :
    WordAt v.ram (cell (procTF i) j) (trapWord x.regs j) := by
  have sa := stack_cell small
  have rd : memLoad z.ram (cell stackTF j) 64 = trapWord x.regs j := by
    rw [b.mem]
    refine ((saveStack_frame y).load ?_).trans (a.words j small).read
    unfold Inside Window
    exact ⟨by omega,by omega,fun _ _ _ => by omega⟩
  have saved := c.words j small
  rw [rd] at saved
  rw [h.mem]
  apply saved.past
  have p := procTF_nat i
  have low : (cell (procTF i) j).toNat = (procTF i).toNat + 8*j := addr_sum _ _ (by omega)
  unfold Separate
  simp only [BitVec.reduceToNat]
  omega

theorem Target.frame (h : Target i u v) (b : SavingCall i y z) (c : Saved i z u) :
    Frame (fun p => OutsideTF (procTF i) p ∧ ¬Window 0x123ff10 56 p) y.ram v.ram := by
  rw [h.mem]
  refine Frame.afterWrite _ _ _ (Frame.trans (m' := z.ram) ?_ ?_) (by decide) ?_
  · rw [b.mem]
    exact (saveStack_frame y).mono fun _ hp hs => hp.2 (by unfold Window at *; omega)
  · exact c.frame.mono fun _ hp => ⟨hp.1,fun hs => hp.2 (by unfold Window at *; omega)⟩
  · intro p hp lo hi
    exact hp.2 (by unfold Window; simp only [BitVec.reduceToNat] at lo hi; omega)

def OutsideCall (i : Fin 16) (p : Addr) :=
  OutsideTF (procTF i) p ∧ ¬ Window 0x123ff10 240 p ∧ ¬ Window 0x62a980 8 p

theorem GuardBytes.outside {p : Addr} (hp : GuardBytes p) (i : Fin 16) : OutsideCall i p := by
  unfold OutsideCall OutsideTF Window
  rw [procTF_nat]
  rcases hp with cur | ⟨j,field⟩
  · unfold Window at cur
    omega
  · unfold Window at field
    omega

structure Fresh (i : Fin 16) (x v : View) : Prop extends Caller i 0x200cae v where
  spAt : v.regs[4] = 0x123ff18
  bx : v.regs[3] = stackTF
  base : v.regs[14] = procAddr i
  stride : v.regs[15] = Schedule.stride i
  ret : WordAt v.ram 0x123ff48 0x2070b2
  words : ∀ j, j < 22 → WordAt v.ram (cell (procTF i) j) (trapWord x.regs j)
  frame : Frame (OutsideCall i) x.ram v.ram

theorem Target.fresh (h : Target i u v) (a : AtDispatch x y)
    (b : SavingCall i y z) (c : Saved i z u) : Fresh i x v := by
  have fr := h.frame b c
  refine ⟨h.caller,h.sp,h.bx,h.proc,h.stride,?_,h.saved a b c,?_⟩
  · apply a.ret.frame fr
    intro j hj
    unfold OutsideTF Window
    rw [addr_sum _ _ (by simp; omega),procTF_nat]
    simp only [BitVec.reduceToNat]
    omega
  · apply Frame.trans (m' := y.ram)
    · exact a.frame.mono fun p hp => ⟨hp.2.2,fun hit => hp.2.1 (by unfold Window at hit ⊢; omega)⟩
    · exact fr.mono fun p hp => ⟨hp.1,fun hit => hp.2.1 (by unfold Window at hit ⊢; omega)⟩

theorem Fresh.guards (h : Fresh i x v) : Frame GuardBytes x.ram v.ram :=
  h.frame.mono fun _ hp => hp.outside i

theorem entry_to_target (pc : x.pc = 0x207070)
    (cur : ramReadU32 x.ram KernelLinkMap.pinned.currentSlotAddr = i.val.toUInt32) :
    Cert 162 x (Fresh i x) := by
  apply Cert.bind (m := 135) (syscall_entry pc)
  intro y a
  have current : memLoad y.ram 0x20d1f0 32 = i.val.toUInt32.toBitVec := by
    refine (a.frame.load ?_).trans ?_
    · unfold Inside OutsideEntry Window
      simp only [BitVec.reduceToNat]
      exact ⟨by omega,by omega,fun _ _ _ => by omega⟩
    · rw [current_load,cur]
  apply Cert.bind (m := 119) (call_save a.pc a.sp a.arg current)
  intro z b
  apply Cert.bind (m := 3) b.save
  intro u c
  exact (call_target b c).weaken fun _ h => h.fresh a b c

end Kernel.Proofs.Direct.SlotModel.SysTransition
