import Kernel.Proofs.FamilyVectorsPollClock
import Kernel.Proofs.SlotStackCopy
import Kernel.Proofs.BorrowFormsPollCopy
import Kernel.Proofs.SysTransitionRetryPlan

namespace Kernel.Proofs.Direct.SlotModel.StackCopy
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
stack_read Borrow.Poll.Fetch.fault
end Kernel.Proofs.Direct.SlotModel.StackCopy

namespace Kernel.Proofs.Direct.SlotModel.Borrow.Poll
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.Direct.SlotModel.StackCopy
open Kernel.Proofs.Direct.SlotModel.SysTransition (AtRetryHandler procWord saved)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {i : Fin 16} {sp : Addr} {xs a : View}

theorem AtRetryHandler.pollFetchK (h : AtRetryHandler i sp xs a) (st : Stack sp)
    (nr : procWord i xs.ram 14 = 30)
    (words : ∀ j, j < 22 → saved a (512+8*j) = procWord i xs.ram j)
    (small : (count a).toNat ≤ 32) (data : Direct.UserMap.LayoutWords a.ram) :
    SCert (3 + 17) a (Fetch i sp 0x20858a a) := by
  have pc : a.pc = 0x208680 := by rw [h.pc,nr]; rfl
  have bufEq : a.regs[6] = buffer a := h.first.trans (words 9 (by decide)).symm
  have cntEq : a.regs[2] = count a := h.second.trans (words 10 (by decide)).symm
  have timEq : a.regs[1] = timeout a := h.third.trans (words 11 (by decide)).symm
  refine (Local.Kernel.Proofs.Direct.SlotModel.SysTransition.poll_size (x := a) pc).bind
    (m := 17) fun z p => ?_
  have ip : z.pc = 0x208691 := by rw [p.pc,cntEq,ite_eq_right (Nat.not_lt.mpr small)]
  have top : z.regs[4] = sp := (p.keep 4 (by decide) (by decide)).trans h.spAt
  have proc7 : z.regs[7] = a.regs[7] := p.keep 7 (by decide) (by decide)
  have procI : z.regs[7] = Schedule.procAddr i := proc7.trans h.proc
  have ptr : z.regs[6] = buffer a := (p.keep 6 (by decide) (by decide)).trans bufEq
  have len : z.regs[2] = count a := (p.keep 2 (by decide) (by decide)).trans cntEq
  have time : z.regs[1] = timeout a := (p.keep 1 (by decide) (by decide)).trans timEq
  have fr : Frame (offStack sp) a.ram z.ram := by rw [p.ram]; exact .refl _
  have word : memLoad z.ram sp 64 = 0x20858a := by rw [p.ram]; exact h.ret
  apply (readEntryK st ip top).weaken
  intro u r
  have req := r.request st procI data fr
  rw [ptr,len] at req
  refine ⟨req,r.si,r.bx.trans ptr,r.bp,r.r12.trans time,r.r13.trans len,r.r14.trans proc7,
    ?_,original_words (r.words st word) (p.keep.mono (by simp)),fr.trans (r.frame st)⟩
  rw [r.r15,len]
  rfl

theorem refusedPost {wr : Bool} {va q len s ret : Addr} {y z : View}
    (p : Direct.UserCopy.Bulk.Result wr i va q len s ret y z)
    (bad : Direct.UserCopy.Access.result y.ram wr i va len ≠ 0) :
    Direct.UserCopy.Bulk.Post (fun _ => False) s ret Direct.UserCopy.Leaf.fault y z := by
  have hz : z.regs[0] ≠ 0 := by rw [p.result]; exact bad
  have fr := p.unchanged (.inr hz)
  have hf : Direct.UserCopy.Access.result y.ram wr i va len = Direct.UserCopy.Leaf.fault :=
    (Direct.UserCopy.Access.result_cases _ _ _ _ _).resolve_left bad
  exact ⟨p.pc,p.sp,p.result.trans hf,p.bx,p.bp,p.r12,p.r13,p.r14,p.r15,fr.mono fun _ a => a.1⟩

end Kernel.Proofs.Direct.SlotModel.Borrow.Poll
