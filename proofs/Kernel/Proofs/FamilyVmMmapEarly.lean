import Kernel.Proofs.FamilyVmMmapSites
import Kernel.Proofs.FamilyVmMmapReject
import Kernel.Proofs.RegistryPCJournal
import Kernel.Proofs.UserAllocRunSlotCalls

namespace Kernel.Proofs.Direct.SlotModel
slot_rule UserAlloc.ip2011a1
slot_rule UserAlloc.ip2011a5
slot_rule UserAlloc.ip2011a9
slot_rule UserAlloc.ip2011ac
slot_rule UserAlloc.ip2011ad
end Kernel.Proofs.Direct.SlotModel

namespace Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
set_option autoImplicit false

def fixedOf (f : Addr) : BitVec 32 :=
  ((((f.setWidth 32).setWidth 64 >>> 4).setWidth 32).setWidth 64 &&& 1#64).setWidth 32

structure MmapAt (u y : View) : Prop where
  pc : y.pc = 0x20b744
  sp : y.regs[4] = 0x123fec0
  addr : y.regs[14] = u.regs[6]
  len : y.regs[13] = u.regs[2]
  frame : Frame (fun p => ¬ Window 0x123fe18 256 p) u.ram y.ram
  bx : memLoad y.ram 0x123fee8#64 64 = u.regs[3]
  r12 : memLoad y.ram 0x123fef0#64 64 = u.regs[12]
  r13 : memLoad y.ram 0x123fef8#64 64 = u.regs[13]
  r14 : memLoad y.ram 0x123ff00#64 64 = u.regs[14]
  r15 : memLoad y.ram 0x123ff08#64 64 = u.regs[15]
  bp : memLoad y.ram 0x123ff10#64 64 = u.regs[5]
  ret : memLoad y.ram 0x123ff18#64 64 = 0x200cae

structure MmapExit (u : View) (v : Addr) (y : View) : Prop where
  pc : y.pc = 0x20ba75
  sp : y.regs[4] = 0x123fec0
  value : y.regs[0] = v
  frame : Frame (fun p => ¬ Window 0x123fe18 256 p) u.ram y.ram
  bx : memLoad y.ram 0x123fee8#64 64 = u.regs[3]
  r12 : memLoad y.ram 0x123fef0#64 64 = u.regs[12]
  r13 : memLoad y.ram 0x123fef8#64 64 = u.regs[13]
  r14 : memLoad y.ram 0x123ff00#64 64 = u.regs[14]
  r15 : memLoad y.ram 0x123ff08#64 64 = u.regs[15]
  bp : memLoad y.ram 0x123ff10#64 64 = u.regs[5]
  ret : memLoad y.ram 0x123ff18#64 64 = 0x200cae

theorem shrZero (f : StatusFlags) (o af : Bool) (a : Addr) :
    condHolds 5#4 (shrSpec f o af 33 a).2 = !(a >>> 33 == 0) := rfl

theorem test32Zero (af : Bool) (v : BitVec 32) : condHolds 4#4 (testSpec af v v) = (v == 0) := by
  change (v &&& v == 0) = _
  rw [BitVec.and_self]

theorem enomem_ne : (0xfffffffffffffff4 : Addr) ≠ KernelObjects.Dispatch.kBlock := by
  rw [Ne,addr_eq]; decide

end Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm

namespace Kernel.Proofs.Registry.PC.Journal
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.Guarantees
open Direct
open Direct.LoaderBoundary (AvoidCert Avoids)
open SlotModel.UserAlloc (stack8)
open SlotModel.UserAlloc.Vm (fixedOf MmapAt MmapExit shrZero test32Zero anonTest anonBit testZero shlZero)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
set_option pp.structureInstances false
set_option linter.unusedSimpArgs false

variable {u y : View}

theorem Checked.Vm.mmapFixed (pc : u.pc = 0x201190) (sp : u.regs[4] = 0x123ff18)
    (ret : memLoad u.ram 0x123ff18 64 = 0x200cae) (len : u.regs[2] ≠ 0)
    (anon : u.regs[8].setWidth 32 &&& 0x20#32 ≠ 0) (fx : fixedOf u.regs[8] ≠ 0)
    (low : u.regs[6] >>> 33 = 0) :
    Journal.Cert 29 u (MmapAt u) := by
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
  apply AvoidCert.jcc32 (Mx.mark _ _ SlotModel.UserAlloc.ip20b735 rfl Mx.unchanged)
    0x20b7f6 0x20b73b (by decide +kernel) (by decide) (by decide)
  · first | rfl | simp
  direct_normalize
  refine AvoidCert.atPc (pc := 0x20b73b) (by simp [StatusFlags.ofRFLAGS_store,shrZero,low]) ?_
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20b73b rfl Mx.unchanged) with [Direct.Form.test32X,Direct.PrepMap.test32X]
  all_goals try first | exact True.intro | (simp [noGuard]; done) | (direct_wide; done)
  apply AvoidCert.jcc32 (Mx.mark _ _ SlotModel.UserAlloc.ip20b73e rfl Mx.unchanged)
    0x20b7f6 0x20b744 (by decide +kernel) (by decide) (by decide)
  · first | rfl | simp
  direct_normalize
  apply AvoidCert.done
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simp only [fixedOf] at fx
    simp [StatusFlags.ofRFLAGS_store,test32Zero] at fx ⊢
    first | simp [fx] | exact fx
  · simp [sp]
  · simp
  · simp
  · direct_frame []
  all_goals first | (direct_readback [sp,ret]) | simp [sp,ret]
  all_goals exact ret

theorem Checked.Vm.mmapMisaligned (h : MmapAt u y) (mis : u.regs[6] <<< 52 ≠ 0) :
    Journal.Cert 4 y (MmapExit u SlotModel.UserAlloc.Vm.einval) := by
  apply AvoidCert.atPc h.pc
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20b744 rfl Mx.unchanged) with [h.addr]
  all_goals try first | exact True.intro | (simp [noGuard]; done) | (direct_wide; done)
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20b747 rfl Mx.unchanged) with [Form.shl64]
  all_goals try first | exact True.intro | (direct_wide; done) | (simp [Form.shl64,noGuard]; done)
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20b74b rfl Mx.unchanged) with []
  all_goals try first | exact True.intro | (simp [noGuard]; done) | (direct_wide; done)
  apply AvoidCert.jcc32 (Mx.mark _ _ SlotModel.UserAlloc.ip20b752 rfl Mx.unchanged)
    0x20ba75 0x20b758 (by decide +kernel) (by decide) (by decide)
  · first | rfl | simp
  direct_normalize
  refine AvoidCert.atPc (pc := 0x20ba75)
    (by simp [StatusFlags.ofRFLAGS_store,shiftCount,shlZero]; first | exact mis | simpa using mis) ?_
  apply AvoidCert.done
  refine ⟨rfl,?_,?_,h.frame,h.bx,h.r12,h.r13,h.r14,h.r15,h.bp,h.ret⟩
  · simp [h.sp]
  · simp [SlotModel.UserAlloc.Vm.einval]

theorem Checked.Vm.mmapEpilogue {v : Addr} (h : MmapExit u v y) :
    Journal.Cert 8 y (fun z => z.pc = 0x200cae ∧ z.regs[4] = 0x123ff20 ∧ z.regs[0] = v ∧
      z.regs[3] = u.regs[3] ∧ z.regs[5] = u.regs[5] ∧ z.regs[12] = u.regs[12] ∧
      z.regs[13] = u.regs[13] ∧ z.regs[14] = u.regs[14] ∧ z.regs[15] = u.regs[15] ∧ z.ram = y.ram) := by
  have rsp : y.regs[4] = 0x123fec0#64 := h.sp
  apply AvoidCert.atPc h.pc
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20ba75 rfl Mx.unchanged) with [rsp]
  all_goals try first | exact True.intro | (simp [noGuard]; done) | (direct_wide; done)
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20ba79 rfl Mx.unchanged) with [h.bx]
  · exact (stack8 (by decide) (by decide)).mono fun _ => SlotModel.Workspace.input
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20ba7a rfl Mx.unchanged) with [h.r12]
  · exact (stack8 (by decide) (by decide)).mono fun _ => SlotModel.Workspace.input
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20ba7c rfl Mx.unchanged) with [h.r13]
  · exact (stack8 (by decide) (by decide)).mono fun _ => SlotModel.Workspace.input
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20ba7e rfl Mx.unchanged) with [h.r14]
  · exact (stack8 (by decide) (by decide)).mono fun _ => SlotModel.Workspace.input
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20ba80 rfl Mx.unchanged) with [h.r15]
  · exact (stack8 (by decide) (by decide)).mono fun _ => SlotModel.Workspace.input
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20ba82 rfl Mx.unchanged) with [h.bp]
  · exact (stack8 (by decide) (by decide)).mono fun _ => SlotModel.Workspace.input
  refine AvoidCert.retTo (Mx.mark _ _ SlotModel.UserAlloc.ip20ba83 rfl Mx.unchanged)
    0x200cae (by decide) (by first | rfl | simp) ?_ ?_ ?_
  all_goals try direct_normalize
  · simpa [View.sp,View.reg] using (stack8 (p := 0x123ff18#64) (by decide)
      (by decide)).mono (Q := Inputs) (fun _ => SlotModel.Workspace.input)
  · simpa [View.sp,View.reg] using h.ret
  apply AvoidCert.done
  refine ⟨rfl,?_,?_,?_,?_,?_,?_,?_,?_,rfl⟩
  · simp [View.put,View.sp,View.reg]
  · simp [View.put,h.value]
  all_goals simp [View.put]

theorem Checked.Vm.mmapOutside (h : MmapAt u y) (al : u.regs[6] <<< 52 = 0)
    (out : (0xfffffffefc110000#64 + u.regs[6]).toNat < 0xfffffffffe110000) :
    Journal.Cert 9 y (MmapExit u 0xfffffffffffffff4) := by
  apply AvoidCert.atPc h.pc
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20b744 rfl Mx.unchanged) with [h.addr]
  all_goals try first | exact True.intro | (simp [noGuard]; done) | (direct_wide; done)
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20b747 rfl Mx.unchanged) with [Form.shl64]
  all_goals try first | exact True.intro | (direct_wide; done) | (simp [Form.shl64,noGuard]; done)
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20b74b rfl Mx.unchanged) with []
  all_goals try first | exact True.intro | (simp [noGuard]; done) | (direct_wide; done)
  apply AvoidCert.jcc32 (Mx.mark _ _ SlotModel.UserAlloc.ip20b752 rfl Mx.unchanged)
    0x20ba75 0x20b758 (by decide +kernel) (by decide) (by decide)
  · first | rfl | simp
  direct_normalize
  refine AvoidCert.atPc (pc := 0x20b758)
    (by simp [StatusFlags.ofRFLAGS_store,shiftCount,shlZero]; first | exact al | simpa using al) ?_
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20b758 rfl Mx.unchanged) with []
  all_goals try first | exact True.intro | (simp [noGuard]; done) | (direct_wide; done)
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20b762 rfl Mx.unchanged)
    with [h.addr,Form.add64,Form.add_value]
  all_goals try first | exact True.intro | (simp [noGuard,Form.add64]; done) | (direct_wide; done)
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20b765 rfl Mx.unchanged) with []
  all_goals try first | exact True.intro | (simp [noGuard]; done) | (direct_wide; done)
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20b76c rfl Mx.unchanged) with [Form.cmpImm32]
  all_goals try first | exact True.intro | (simp [noGuard,Form.cmpImm32]; done) | (direct_wide; done)
  apply AvoidCert.jcc32 (Mx.mark _ _ SlotModel.UserAlloc.ip20b773 rfl Mx.unchanged)
    0x20ba75 0x20b779 (by decide +kernel) (by decide) (by decide)
  · first | rfl | simp
  direct_normalize
  have cmp (a b : Addr) : condHolds 2#4 (cmpSpec a b) = decide (a.toNat < b.toNat) := rfl
  refine AvoidCert.atPc (pc := 0x20ba75)
    (by simp [StatusFlags.ofRFLAGS_store,cmp]; first | exact out | simpa using out) ?_
  apply AvoidCert.done
  refine ⟨rfl,?_,?_,h.frame,h.bx,h.r12,h.r13,h.r14,h.r15,h.bp,h.ret⟩
  · simp [h.sp]
  · simp

theorem Checked.Vm.mmapTooLong (h : MmapAt u y) (al : u.regs[6] <<< 52 = 0)
    (inside : ¬ (0xfffffffefc110000#64 + u.regs[6]).toNat < (0xfffffffffe110000#64 : Addr).toNat)
    (long : (0x102000000#64 - u.regs[6] + 0x1ef0000#64).toNat < u.regs[2].toNat) :
    Journal.Cert 14 y (MmapExit u 0xfffffffffffffff4) := by
  have cmp (a b : Addr) : condHolds 2#4 (cmpSpec a b) = decide (a.toNat < b.toNat) := rfl
  apply AvoidCert.atPc h.pc
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20b744 rfl Mx.unchanged) with [h.addr]
  all_goals try first | exact True.intro | (simp [noGuard]; done) | (direct_wide; done)
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20b747 rfl Mx.unchanged) with [Form.shl64]
  all_goals try first | exact True.intro | (direct_wide; done) | (simp [Form.shl64,noGuard]; done)
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20b74b rfl Mx.unchanged) with []
  all_goals try first | exact True.intro | (simp [noGuard]; done) | (direct_wide; done)
  apply AvoidCert.jcc32 (Mx.mark _ _ SlotModel.UserAlloc.ip20b752 rfl Mx.unchanged)
    0x20ba75 0x20b758 (by decide +kernel) (by decide) (by decide)
  · first | rfl | simp
  direct_normalize
  refine AvoidCert.atPc (pc := 0x20b758)
    (by simp [StatusFlags.ofRFLAGS_store,shiftCount,shlZero]; first | exact al | simpa using al) ?_
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20b758 rfl Mx.unchanged) with []
  all_goals try first | exact True.intro | (simp [noGuard]; done) | (direct_wide; done)
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20b762 rfl Mx.unchanged)
    with [h.addr,Form.add64,Form.add_value]
  all_goals try first | exact True.intro | (simp [noGuard,Form.add64]; done) | (direct_wide; done)
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20b765 rfl Mx.unchanged) with []
  all_goals try first | exact True.intro | (simp [noGuard]; done) | (direct_wide; done)
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20b76c rfl Mx.unchanged) with [Form.cmpImm32]
  all_goals try first | exact True.intro | (simp [noGuard,Form.cmpImm32]; done) | (direct_wide; done)
  apply AvoidCert.jcc32 (Mx.mark _ _ SlotModel.UserAlloc.ip20b773 rfl Mx.unchanged)
    0x20ba75 0x20b779 (by decide +kernel) (by decide) (by decide)
  · first | rfl | simp
  direct_normalize
  refine AvoidCert.atPc (pc := 0x20b779)
    (by rw [cmp,decide_eq_false inside]; rfl) ?_
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20b779 rfl Mx.unchanged) with []
  all_goals try first | exact True.intro | (simp [noGuard]; done) | (direct_wide; done)
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20b783 rfl Mx.unchanged)
    with [h.addr,Direct.UserMap.sub64,Direct.UserMap.sub_value]
  all_goals try first | exact True.intro | (simp [noGuard,Direct.UserMap.sub64]; done) | (direct_wide; done)
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20b786 rfl Mx.unchanged)
    with [Form.addImm32,Form.add_value]
  all_goals try first | exact True.intro | (simp [noGuard,Form.addImm32]; done) | (direct_wide; done)
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20b78d rfl Mx.unchanged) with [h.len,Form.cmp64]
  all_goals try first | exact True.intro | (simp [noGuard,Form.cmp64]; done) | (direct_wide; done)
  apply AvoidCert.jcc32 (Mx.mark _ _ SlotModel.UserAlloc.ip20b790 rfl Mx.unchanged)
    0x20ba75 0x20b796 (by decide +kernel) (by decide) (by decide)
  · first | rfl | simp
  direct_normalize
  refine AvoidCert.atPc (pc := 0x20ba75)
    (by rw [cmp,decide_eq_true long]; rfl) ?_
  apply AvoidCert.done
  refine ⟨rfl,?_,?_,h.frame,h.bx,h.r12,h.r13,h.r14,h.r15,h.bp,h.ret⟩
  · simp [h.sp]
  · simp

end Kernel.Proofs.Registry.PC.Journal
