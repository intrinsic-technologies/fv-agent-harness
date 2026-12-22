import Kernel.Proofs.FamilyVmMmapEarly

namespace Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
set_option autoImplicit false

structure MmapPro (u y : View) : Prop where
  pc : y.pc = 0x20b735
  sp : y.regs[4] = 0x123fec0
  bpr : y.regs[5] = 0x123ff10
  addr : y.regs[14] = u.regs[6]
  len : y.regs[13] = u.regs[2]
  fixed : y.regs[12].setWidth 32 = fixedOf u.regs[8]
  high : condHolds 5#4 (StatusFlags.ofRFLAGS y.flags) = !(u.regs[6] >>> 33 == 0)
  frame : Frame (fun p => ¬ Window 0x123fe18 256 p) u.ram y.ram
  bx : memLoad y.ram 0x123fee8#64 64 = u.regs[3]
  r12 : memLoad y.ram 0x123fef0#64 64 = u.regs[12]
  r13 : memLoad y.ram 0x123fef8#64 64 = u.regs[13]
  r14 : memLoad y.ram 0x123ff00#64 64 = u.regs[14]
  r15 : memLoad y.ram 0x123ff08#64 64 = u.regs[15]
  bp : memLoad y.ram 0x123ff10#64 64 = u.regs[5]
  ret : memLoad y.ram 0x123ff18#64 64 = 0x200cae
  proc : memLoad y.ram 0x123fee0#64 64 = u.regs[7]

end Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm

namespace Kernel.Proofs.Registry.PC.Journal
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.Guarantees
open Direct
open Direct.LoaderBoundary (AvoidCert Avoids)
open SlotModel.UserAlloc (stack8)
open SlotModel.UserAlloc.Vm (fixedOf MmapPro shrZero anonTest anonBit testZero)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
set_option pp.structureInstances false
set_option linter.unusedSimpArgs false

variable {u : View}

theorem Checked.Vm.mmapPro (pc : u.pc = 0x201190) (sp : u.regs[4] = 0x123ff18)
    (ret : memLoad u.ram 0x123ff18 64 = 0x200cae) (len : u.regs[2] ≠ 0)
    (anon : u.regs[8].setWidth 32 &&& 0x20#32 ≠ 0) :
    Journal.Cert 26 u (MmapPro u) := by
  apply AvoidCert.atPc pc
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip201190 rfl Mx.unchanged) with [sp]
  · exact stack8 (by decide) (by decide)
  · exact above (by decide) (by decide)
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip201191 rfl Mx.unchanged) with [sp]
  all_goals try first | exact True.intro | (simp [noGuard]; done) | (direct_wide; done)
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip201194 rfl Mx.unchanged) with []
  all_goals try first | exact True.intro | (simp [noGuard]; done) | (direct_wide; done)
  apply AvoidCert.jcc (Mx.mark _ _ SlotModel.UserAlloc.ip201197 rfl Mx.unchanged)
    0x2011b2 0x201199 (by decide +kernel) rfl (by decide)
  · first | rfl | simp
  direct_normalize
  refine AvoidCert.atPc (pc := 0x201199) (by simp [StatusFlags.ofRFLAGS_store,testZero]; first | exact len | simpa using len) ?_
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip201199 rfl Mx.unchanged)
    with [Direct.PrepCert.Form.move32X]
  all_goals try first | exact True.intro | (simp [noGuard,Direct.PrepCert.Form.move32X]; done) | (direct_wide; done)
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20119c rfl Mx.unchanged)
    with [Direct.PrepMap.and32Imm8,Direct.UserAlloc.and_value]
  all_goals try first | exact True.intro | (simp [noGuard,Direct.PrepMap.and32Imm8]; done) | (direct_wide; done)
  apply AvoidCert.jcc (Mx.mark _ _ SlotModel.UserAlloc.ip20119f rfl Mx.unchanged)
    0x2011b2 0x2011a1 (by decide +kernel) rfl (by decide)
  · first | rfl | simp
  direct_normalize
  refine AvoidCert.atPc (pc := 0x2011a1) (by simp [anonTest,anonBit]; first | exact anon | simpa using anon) ?_
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip2011a1 rfl Mx.unchanged)
    with [Direct.UserAlloc.shr32X,Direct.UserAlloc.shr32_value]
  all_goals try first | exact True.intro | (simp [noGuard,Direct.UserAlloc.shr32X]; done) | (direct_wide; done)
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip2011a5 rfl Mx.unchanged)
    with [Direct.UserAlloc.and32Imm8X,Direct.UserAlloc.and_value]
  all_goals try first | exact True.intro | (simp [noGuard,Direct.UserAlloc.and32Imm8X]; done) | (direct_wide; done)
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip2011a9 rfl Mx.unchanged)
    with [Direct.PrepCert.Form.move32X]
  all_goals try first | exact True.intro | (simp [noGuard,Direct.PrepCert.Form.move32X]; done) | (direct_wide; done)
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip2011ac rfl Mx.unchanged) with [sp]
  · exact (stack8 (by decide) (by decide)).mono fun _ => SlotModel.Workspace.input
  apply AvoidCert.jump (Mx.mark _ _ SlotModel.UserAlloc.ip2011ad rfl Mx.unchanged)
    0x20b710 (by decide +kernel) (by decide)
  · first | rfl | simp
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20b710 rfl Mx.unchanged) with [sp]
  · exact stack8 (by decide) (by decide)
  · exact above (by decide) (by decide)
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20b711 rfl Mx.unchanged) with [sp]
  all_goals try first | exact True.intro | (simp [noGuard]; done) | (direct_wide; done)
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20b714 rfl Mx.unchanged) with [sp]
  · exact stack8 (by decide) (by decide)
  · exact above (by decide) (by decide)
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20b716 rfl Mx.unchanged) with [sp]
  · exact stack8 (by decide) (by decide)
  · exact above (by decide) (by decide)
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20b718 rfl Mx.unchanged) with [sp]
  · exact stack8 (by decide) (by decide)
  · exact above (by decide) (by decide)
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20b71a rfl Mx.unchanged) with [sp]
  · exact stack8 (by decide) (by decide)
  · exact above (by decide) (by decide)
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20b71c rfl Mx.unchanged) with [sp]
  · exact stack8 (by decide) (by decide)
  · exact above (by decide) (by decide)
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20b71d rfl Mx.unchanged) with [sp,Direct.Form.subImm8,Direct.Form.sub_value]
  all_goals try first | exact True.intro | (simp [noGuard]; done) | (direct_wide; done)
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20b721 rfl Mx.unchanged)
    with [Direct.PrepCert.Form.move32X]
  all_goals try first | exact True.intro | (simp [noGuard,Direct.PrepCert.Form.move32X]; done) | (direct_wide; done)
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20b724 rfl Mx.unchanged) with []
  all_goals try first | exact True.intro | (simp [noGuard]; done) | (direct_wide; done)
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20b727 rfl Mx.unchanged) with []
  all_goals try first | exact True.intro | (simp [noGuard]; done) | (direct_wide; done)
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20b72a rfl Mx.unchanged) with [sp]
  · exact stack8 (by decide) (by decide)
  · exact above (by decide) (by decide)
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20b72e rfl Mx.unchanged) with []
  all_goals try first | exact True.intro | (simp [noGuard]; done) | (direct_wide; done)
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20b731 rfl Mx.unchanged) with [Form.shr64]
  all_goals try first | exact True.intro | (simp [noGuard,Form.shr64]; done) | (direct_wide; done)
  apply AvoidCert.done
  refine ⟨rfl,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simp [sp]
  · simp [sp]
  · simp
  · simp
  · first | rfl | simp [fixedOf]
  · simp [StatusFlags.ofRFLAGS_store,shiftCount,shrZero]
  · direct_frame []
  all_goals first | (direct_readback [sp,ret]) | simp [sp,ret]
  all_goals exact ret

end Kernel.Proofs.Registry.PC.Journal
