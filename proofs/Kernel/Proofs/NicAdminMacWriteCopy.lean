import Kernel.Proofs.NicAdminMacWriteStack
import Kernel.Proofs.DwordCompareWriteCopy

macro "scert_full " site:term:max " with " "[" facts:term,* "]" : tactic => `(tactic|
  (refine Kernel.Proofs.Direct.SlotModel.StackCopy.SCert.issue $site ?_ ?_
     (fun _ => Kernel.Proofs.Direct.SlotModel.StackCopy.InStack.nil)
     (Kernel.Proofs.Direct.SlotModel.StackCopy.tame_auto $site rfl
       Kernel.Proofs.Direct.SlotModel.StackCopy.mxField_rfl) (fun _ => ?_)
   case refine_1 => first | rfl | (direct_regs [$facts,*]; done)
   all_goals try direct_regs [Kernel.Proofs.Direct.SlotModel.Form.push,Kernel.Proofs.Direct.SlotModel.Form.pushX,
     Kernel.Proofs.Direct.SlotModel.Form.storeImm,Kernel.Proofs.Direct.SlotModel.Form.call,
     Kernel.Proofs.Direct.SlotModel.Form.store64,
     Kernel.Proofs.Direct.Form.imm32X,Kernel.Proofs.Direct.Form.subImm8,
     Kernel.Proofs.Direct.Form.jcc32,Kernel.Proofs.Direct.Form.jump,Kernel.Proofs.Direct.Form.jmp8,
     Kernel.Proofs.Direct.Form.jmp32,Kernel.Proofs.Direct.Form.move,Kernel.Proofs.Direct.Form.imm32,
     Kernel.Proofs.Direct.Form.xor32,Kernel.Proofs.Direct.Form.nop,Kernel.Proofs.Direct.Form.load32,
     Kernel.Proofs.Direct.Form.add8,Kernel.Proofs.Direct.Form.compare8,Kernel.Proofs.Direct.Form.jcc,
     Kernel.Proofs.Direct.Form.pop,Kernel.Proofs.Direct.Form.ret,Kernel.Proofs.Direct.Form.load64,
     Kernel.Proofs.Direct.Form.cmp64,Kernel.Proofs.Direct.shortReg,$facts,*]))

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open scoped X86.Machine.Hardware
open Kernel.Proofs.Direct Kernel.Proofs.Direct.SlotModel

theorem Kernel.Proofs.Direct.SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.DwordCompare.Write.toCopy
    {x : View} {s : Addr} {path : Bool}
    (pc : x.pc = DwordCompare.Write.copySite path) (sp : x.regs[4] = s+80)
    (area : DwordCompare.Write.CopyArea s) :
    StackCopy.SCert 3 x (· = DwordCompare.Write.atCopy path s x) := by
  have off : s+80#64-8#64 = s+72#64 := by
    rw [show s+80#64 = s+72#64+8#64 from (BitVec.add_assoc s 72 8).symm,BitVec.add_sub_cancel]
  have lo := area.lo
  have hi := area.hi
  have e72 : (s+72#64).toNat = s.toNat+72 := addr_sum s 72 (by omega)
  apply StackCopy.Rules.atPc pc
  cases path
  · scert_full DwordCompare.Write.ip2027ec with []
    scert_full DwordCompare.Write.ip2027f1 with []
    refine StackCopy.Rules.callAt DwordCompare.Write.ip2027f4 0x205970 0x2027f9 (by decide) rfl
      (by decide) rfl ?_ ?_ ?_ (.done ?_)
    · simpa [View.sp,View.reg,sp,off] using area.inside.sub 72 8 (by decide)
    · simp [View.sp,View.reg,sp,off]
      omega
    · simp [View.sp,View.reg,sp,off]
      omega
    · simp [DwordCompare.Write.atCopy,View.sp,View.reg,View.put,sp,off,
        DwordCompare.Write.kbuf,DwordCompare.Write.copyRet]
  · scert_full DwordCompare.Write.ip202856 with []
    scert_full DwordCompare.Write.ip20285b with []
    refine StackCopy.Rules.callAt DwordCompare.Write.ip20285e 0x205970 0x202863 (by decide) rfl
      (by decide) rfl ?_ ?_ ?_ (.done ?_)
    · simpa [View.sp,View.reg,sp,off] using area.inside.sub 72 8 (by decide)
    · simp [View.sp,View.reg,sp,off]
      omega
    · simp [View.sp,View.reg,sp,off]
      omega
    · simp [DwordCompare.Write.atCopy,View.sp,View.reg,View.put,sp,off,
        DwordCompare.Write.kbuf,DwordCompare.Write.copyRet]
