import Kernel.Proofs.NetRunTxStatus
import Kernel.Proofs.HighCopyStackLeaf

namespace Kernel.Proofs.Direct.SlotModel.StackOnly
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

theorem DwordCompare.Area.inside {a : Addr} {n : Nat} (h : SlotModel.DwordCompare.Area a n) :
    Inside Workspace a n :=
  ⟨Nat.le_trans h.hi (by decide),Nat.le_trans (by decide) h.lo,
    fun _ p q => ⟨Nat.le_trans h.lo p,Nat.lt_of_lt_of_le q h.hi⟩⟩

highcopy_stack_rule ProcessRun.checkCap
highcopy_stack_rule DwordCompare.txCap
highcopy_stack_rule DwordCompare.online
highcopy_stack_rule DwordCompare.txOnline
highcopy_stack_rule DwordCompare.txEnter
highcopy_stack_rule DwordCompare.txCheck
highcopy_stack_rule DwordCompare.txBegin
highcopy_stack_rule DwordCompare.txExit
highcopy_stack_rule NetRun.Send.leave
highcopy_stack_rule NetRun.Send.checkLength
highcopy_stack_rule NetRun.Send.invalidLength
highcopy_stack_rule NetRun.Send.copyCall
highcopy_stack_rule NetRun.Send.checkCopy
highcopy_stack_rule NetRun.Send.setupFilter
highcopy_stack_rule NetRun.Send.failedCopy
highcopy_stack_rule NetRun.Send.copied

namespace NetRun.Send
open Kernel.Proofs.Direct.SlotModel.NetRun.Send (copyStack)
open Kernel.Proofs.Direct.SlotModel.DwordCompare (TxSaved)

private theorem copyIx2 : 2 < Int.toNat 32 := by decide
private theorem copyIx3 : 3 < Int.toNat 32 := by decide
private theorem copyIx6 : 6 < Int.toNat 32 := by decide
private theorem copyIx15 : 15 < Int.toNat 32 := by decide

structure ToCopy (x y : View) : Prop where
  request : UserCopy.Bulk.Request x.ram false 0 (getElem x.regs 6 copyIx6) (getElem x.regs 2 copyIx2) copyStack 0x2094fe y
  dest : (getElem y.regs 6 copyIx6) = 0x1620000
  bx : (getElem y.regs 3 copyIx3) = (getElem x.regs 2 copyIx2)
  r15 : (getElem y.regs 15 copyIx15) = (getElem x.regs 15 copyIx15)
  saved : TxSaved x.regs 0x123ff00 0x200cae y.ram
  frame : Frame (fun p => ¬ Window 0x123fef8 32 p) x.ram y.ram

theorem ToCopy.slot {x y : View} (h : ToCopy x y) : SlotModel.NetRun.Send.ToCopy x y := by
  have r := h.request
  exact ⟨⟨⟨r.pc,r.sp,r.stack.mono (fun _ => Workspace.slot),r.fetch,r.target⟩,
    r.procArg,r.start,r.size,r.data,r.frame,r.lo,r.hi⟩,h.dest,h.bx,h.r15,h.saved,h.frame⟩

end NetRun.Send

highcopy_stack_rule NetRun.Send.enterCopy

end Kernel.Proofs.Direct.SlotModel.StackOnly
