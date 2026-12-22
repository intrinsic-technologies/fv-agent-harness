import Kernel.Proofs.NicAdminMacWriteLow
import Kernel.Proofs.DwordCompareWritePaths
import Kernel.Proofs.NicAdminMacWriteSteps

macro "scert_step " site:term:max " with " "[" facts:term,* "]" : tactic => `(tactic|
  (refine Kernel.Proofs.Direct.SlotModel.StackCopy.SCert.issue $site ?_ ?_
     (fun _ => Kernel.Proofs.Direct.SlotModel.StackCopy.InStack.nil)
     (Kernel.Proofs.Direct.SlotModel.StackCopy.tame_auto $site rfl
       Kernel.Proofs.Direct.SlotModel.StackCopy.mxField_rfl) (fun _ => ?_)
   case refine_1 => first | rfl | (direct_regs [$facts,*]; done)
   all_goals try direct_regs [Kernel.Proofs.Direct.Form.move,$facts,*]))

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open scoped X86.Machine.Hardware
open Kernel.Proofs.Direct Kernel.Proofs.Direct.SlotModel

theorem Kernel.Proofs.Direct.SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.DwordCompare.Write.enter
    {a ret : Addr} {x : View} (pc : x.pc = 0x202720) (sp : x.regs[4] = a+24)
    (area : DwordCompare.Area a 32) (fetch : memLoad x.ram (a+24) 64 = ret) :
    StackCopy.SCert 4 x (DwordCompare.Write.Pushed x a ret) := by
  have s24 : a+24#64-8#64 = a+16#64 := by
    rw [show a+24#64 = a+16#64+8#64 from (BitVec.add_assoc a 16 8).symm,BitVec.add_sub_cancel]
  have s16 : a+16#64-8#64 = a+8#64 := by
    rw [show a+16#64 = a+8#64+8#64 from (BitVec.add_assoc a 8 8).symm,BitVec.add_sub_cancel]
  have hi := area.hi
  have lo := area.lo
  have e8 : (a+8#64).toNat = a.toNat+8 := addr_sum a 8 (by omega)
  have e16 : (a+16#64).toNat = a.toNat+16 := addr_sum a 16 (by omega)
  apply StackCopy.Rules.atPc pc
  refine StackCopy.SCert.issue DwordCompare.Write.ip202720 rfl ?_ ?_
    SysTransition.ip202720_tame (fun _ => ?_)
  · direct_regs [Form.push,sp,s24]
    exact area.inside.sub 16 8 (by decide)
  · intro sample
    direct_regs [Form.push,sp,s24]
    exact StackCopy.InStack.store (by omega) (by omega)
  try direct_regs [Form.push,sp,s24]
  scert_step DwordCompare.Write.ip202721 with []
  refine StackCopy.SCert.issue DwordCompare.Write.ip202724 rfl ?_ ?_
    (StackCopy.tame_auto DwordCompare.Write.ip202724 rfl StackCopy.mxField_rfl) (fun _ => ?_)
  · direct_regs [Form.pushX,s16]
    exact area.inside.sub 8 8 (by decide)
  · intro sample
    direct_regs [Form.pushX,s16]
    exact StackCopy.InStack.store (by omega) (by omega)
  try direct_regs [Form.pushX,s16]
  refine StackCopy.SCert.issue DwordCompare.Write.ip202726 rfl ?_ ?_
    (StackCopy.tame_auto DwordCompare.Write.ip202726 rfl StackCopy.mxField_rfl) (fun _ => ?_)
  · direct_regs [Form.push,BitVec.add_sub_cancel]
    simpa using area.inside.sub 0 8 (by decide)
  · intro sample
    direct_regs [Form.push,BitVec.add_sub_cancel]
    exact StackCopy.InStack.store lo (by omega)
  try direct_regs [Form.push,BitVec.add_sub_cancel]
  apply StackCopy.SCert.done
  refine ⟨rfl,by simp,by simp,?_,rfl,DwordCompare.Write.saved area fetch,
    DwordCompare.Write.stackFrame x area⟩
  intro j hj keep
  simp at keep
  simp [Ne.symm keep.1,Ne.symm keep.2]

namespace Kernel.Proofs.Direct.SlotModel.StackCopy
stack_read DwordCompare.Write.Caller.start
stack_read DwordCompare.Write.dispatch
stack_read DwordCompare.Write.aboveLimit
stack_read DwordCompare.Write.invalidSlot
stack_read DwordCompare.Write.wrongKind
stack_read DwordCompare.Write.readOnly
stack_read DwordCompare.Write.preparePipe
stack_read DwordCompare.Write.prepareFile
stack_read DwordCompare.Write.PipePath.noReaders
stack_read DwordCompare.Write.PipePath.zero
stack_read DwordCompare.Write.PipePath.blocked
stack_read DwordCompare.Write.PipePath.transfer
end Kernel.Proofs.Direct.SlotModel.StackCopy
