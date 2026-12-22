import Kernel.Proofs.FamilyVectorsPollFreshClock

namespace Kernel.Proofs.Direct.SlotModel.Borrow.Poll
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.Direct.SlotModel.StackCopy
open Kernel.Proofs.Direct.SlotModel.SysTransition (WideKeep widen_kfree widen_klow)
open Kernel.Proofs.Direct.ProcessRun (fieldAddr field_nat)
open Kernel.Proofs.Direct.Schedule (procAddr)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {i : Fin 16} {t ret : Addr} {a : View}

theorem freshFetchK (st : Stack t) (pc : a.pc = 0x208680) (top : a.regs[4] = t)
    (proc : a.regs[7] = procAddr i) (bufEq : a.regs[6] = buffer a) (cntEq : a.regs[2] = count a)
    (timEq : a.regs[1] = timeout a) (word : memLoad a.ram t 64 = ret)
    (small : (count a).toNat ≤ 32) (data : Direct.UserMap.LayoutWords a.ram) :
    SCert (3 + 17) a (Fetch i t ret a) := by
  refine (Local.Kernel.Proofs.Direct.SlotModel.SysTransition.poll_size (x := a) pc).bind
    (m := 17) fun z p => ?_
  have ip : z.pc = 0x208691 := by rw [p.pc,cntEq,ite_eq_right (Nat.not_lt.mpr small)]
  have top' : z.regs[4] = t := (p.keep 4 (by decide) (by decide)).trans top
  have proc7 : z.regs[7] = a.regs[7] := p.keep 7 (by decide) (by decide)
  have procI : z.regs[7] = procAddr i := proc7.trans proc
  have ptr : z.regs[6] = buffer a := (p.keep 6 (by decide) (by decide)).trans bufEq
  have len : z.regs[2] = count a := (p.keep 2 (by decide) (by decide)).trans cntEq
  have time : z.regs[1] = timeout a := (p.keep 1 (by decide) (by decide)).trans timEq
  have fr : Frame (offStack t) a.ram z.ram := by rw [p.ram]; exact .refl _
  have word' : memLoad z.ram t 64 = ret := by rw [p.ram]; exact word
  apply (readEntryK st ip top').weaken
  intro u r
  have req := r.request st procI data fr
  rw [ptr,len] at req
  refine ⟨req,r.si,r.bx.trans ptr,r.bp,r.r12.trans time,r.r13.trans len,r.r14.trans proc7,
    ?_,original_words (r.words st word') (p.keep.mono (by simp)),fr.trans (r.frame st)⟩
  rw [r.r15,len]
  rfl

end Kernel.Proofs.Direct.SlotModel.Borrow.Poll
