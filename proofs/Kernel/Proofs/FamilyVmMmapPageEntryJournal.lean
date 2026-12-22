import Kernel.Proofs.FamilyVmMmapHuge

namespace Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
set_option autoImplicit false

structure MmapPageAt (u y : View) : Prop where
  pc : y.pc = 0x20b80c
  sp : y.regs[4] = 0x123fec0
  bpr : y.regs[5] = 0x123ff10
  addr : y.regs[14] = u.regs[6]
  len : y.regs[13] = u.regs[2]
  fixed : y.regs[12].setWidth 32 = fixedOf u.regs[8]
  frame : Frame (fun p => ¬ Window 0x123fe18 256 p) u.ram y.ram
  bx : memLoad y.ram 0x123fee8#64 64 = u.regs[3]
  r12 : memLoad y.ram 0x123fef0#64 64 = u.regs[12]
  r13 : memLoad y.ram 0x123fef8#64 64 = u.regs[13]
  r14 : memLoad y.ram 0x123ff00#64 64 = u.regs[14]
  r15 : memLoad y.ram 0x123ff08#64 64 = u.regs[15]
  bp : memLoad y.ram 0x123ff10#64 64 = u.regs[5]
  ret : memLoad y.ram 0x123ff18#64 64 = 0x200cae
  proc : memLoad y.ram 0x123fee0#64 64 = u.regs[7]

structure PageFirstCall (u y z : View) : Prop where
  pc : z.pc = 0x205370
  sp : z.regs[4] = 0x123feb8
  bp : z.regs[5] = 0x123ff10
  di : z.regs[7] = memLoad y.ram 0x123fee0 64
  va : z.regs[6] = 0x102000000
  bx : z.regs[3] = 0x102000000
  size : z.regs[15] = Direct.UserAlloc.pageUp u.regs[2]
  ram : z.ram = memStore (memStore (memStore (memStore y.ram 0x123fedc (y.regs[12].setWidth 32))
    0x123fed0 y.regs[14]) 0x123fec8 y.regs[13]) 0x123feb8 (0x20b83c : Addr)

theorem stack4 {p : Addr} (lo : 0x1220000 ≤ p.toNat) (hi : p.toNat + 4 ≤ 0x1240000) :
    Inside Workspace p 4 :=
  ⟨by omega,by omega,fun _ a b => .inr (.inl ⟨by omega,by omega⟩)⟩

end Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm

namespace Kernel.Proofs.Registry.PC.Journal
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.Guarantees
open Direct
open Direct.LoaderBoundary (AvoidCert Avoids)
open SlotModel.UserAlloc (stack8)
open SlotModel.UserAlloc.Vm (fixedOf MmapPro MmapPageAt PageFirstCall test32Zero test32Nonzero stack4)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
set_option pp.structureInstances false
set_option linter.unusedSimpArgs false

variable {u y : View}

theorem Checked.Vm.mmapPageHigh (h : MmapPro u y) (hi : u.regs[6] >>> 33 ≠ 0)
    (small : ¬ (0x1fffff#64 : Addr).toNat < u.regs[2].toNat) (nf : fixedOf u.regs[8] = 0) :
    Journal.Cert 5 y (MmapPageAt u) := by
  have jne : condHolds 5#4 (StatusFlags.ofRFLAGS y.flags) = true := by
    rw [h.high]; simpa using hi
  have ja (a b : Addr) : condHolds 7#4 (cmpSpec a b) = decide (b.toNat < a.toNat) := PrepParams.cmp_ja a b
  apply AvoidCert.atPc h.pc
  apply AvoidCert.jcc32 (Mx.mark _ _ SlotModel.UserAlloc.ip20b735 rfl Mx.unchanged)
    0x20b7f6 0x20b73b (by decide +kernel) (by decide) (by decide)
  · first | rfl | simp
  refine AvoidCert.atPc (pc := 0x20b7f6) (ite_eq_left jne) ?_
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20b7f6 rfl Mx.unchanged) with [h.len,Form.cmpImm32]
  all_goals try first | exact True.intro | (simp [noGuard,Form.cmpImm32]; done) | (direct_wide; done)
  apply AvoidCert.jcc32 (Mx.mark _ _ SlotModel.UserAlloc.ip20b7fd rfl Mx.unchanged)
    0x20b8f0 0x20b803 (by decide +kernel) (by decide) (by decide)
  · first | rfl | simp
  direct_normalize
  refine AvoidCert.atPc (pc := 0x20b803) (by rw [ja,decide_eq_false small]; rfl) ?_
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20b803 rfl Mx.unchanged)
    with [Direct.Form.test32X,Direct.PrepMap.test32X]
  all_goals try first | exact True.intro | (simp [noGuard]; done) | (direct_wide; done)
  apply AvoidCert.jcc32 (Mx.mark _ _ SlotModel.UserAlloc.ip20b806 rfl Mx.unchanged)
    0x20b8f0 0x20b80c (by decide +kernel) (by decide) (by decide)
  · first | rfl | simp
  direct_normalize
  have hf := h.fixed
  refine AvoidCert.atPc (pc := 0x20b80c)
    (by simp only [StatusFlags.ofRFLAGS_store,test32Nonzero,hf]; simpa using nf) ?_
  apply AvoidCert.done
  exact ⟨rfl,h.sp,h.bpr,h.addr,h.len,h.fixed,h.frame,h.bx,h.r12,h.r13,h.r14,h.r15,h.bp,h.ret,h.proc⟩

theorem Checked.Vm.mmapPageLow (h : MmapPro u y) (lo : u.regs[6] >>> 33 = 0)
    (small : ¬ (0x1fffff#64 : Addr).toNat < u.regs[2].toNat) (nf : fixedOf u.regs[8] = 0) :
    Journal.Cert 7 y (MmapPageAt u) := by
  have jne : condHolds 5#4 (StatusFlags.ofRFLAGS y.flags) = false := by
    rw [h.high]; simp [lo]
  have ja (a b : Addr) : condHolds 7#4 (cmpSpec a b) = decide (b.toNat < a.toNat) := PrepParams.cmp_ja a b
  have hf := h.fixed
  apply AvoidCert.atPc h.pc
  apply AvoidCert.jcc32 (Mx.mark _ _ SlotModel.UserAlloc.ip20b735 rfl Mx.unchanged)
    0x20b7f6 0x20b73b (by decide +kernel) (by decide) (by decide)
  · first | rfl | simp
  refine AvoidCert.atPc (pc := 0x20b73b) (by first | (rw [jne]; rfl) | simp [jne]) ?_
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20b73b rfl Mx.unchanged)
    with [Direct.Form.test32X,Direct.PrepMap.test32X]
  all_goals try first | exact True.intro | (simp [noGuard]; done) | (direct_wide; done)
  apply AvoidCert.jcc32 (Mx.mark _ _ SlotModel.UserAlloc.ip20b73e rfl Mx.unchanged)
    0x20b7f6 0x20b744 (by decide +kernel) (by decide) (by decide)
  · first | rfl | simp
  direct_normalize
  refine AvoidCert.atPc (pc := 0x20b7f6)
    (by simp only [StatusFlags.ofRFLAGS_store,test32Zero,hf]; simpa using nf) ?_
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20b7f6 rfl Mx.unchanged) with [h.len,Form.cmpImm32]
  all_goals try first | exact True.intro | (simp [noGuard,Form.cmpImm32]; done) | (direct_wide; done)
  apply AvoidCert.jcc32 (Mx.mark _ _ SlotModel.UserAlloc.ip20b7fd rfl Mx.unchanged)
    0x20b8f0 0x20b803 (by decide +kernel) (by decide) (by decide)
  · first | rfl | simp
  direct_normalize
  refine AvoidCert.atPc (pc := 0x20b803) (by rw [ja,decide_eq_false small]; rfl) ?_
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20b803 rfl Mx.unchanged)
    with [Direct.Form.test32X,Direct.PrepMap.test32X]
  all_goals try first | exact True.intro | (simp [noGuard]; done) | (direct_wide; done)
  apply AvoidCert.jcc32 (Mx.mark _ _ SlotModel.UserAlloc.ip20b806 rfl Mx.unchanged)
    0x20b8f0 0x20b80c (by decide +kernel) (by decide) (by decide)
  · first | rfl | simp
  direct_normalize
  refine AvoidCert.atPc (pc := 0x20b80c)
    (by simp only [StatusFlags.ofRFLAGS_store,test32Nonzero,hf]; simpa using nf) ?_
  apply AvoidCert.done
  exact ⟨rfl,h.sp,h.bpr,h.addr,h.len,h.fixed,h.frame,h.bx,h.r12,h.r13,h.r14,h.r15,h.bp,h.ret,h.proc⟩

theorem Checked.Vm.pageSetup (h : MmapPageAt u y) : Journal.Cert 9 y (PageFirstCall u y) := by
  apply AvoidCert.atPc h.pc
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20b80c rfl Mx.unchanged) with [h.bpr,SlotModel.Form.store32X]
  · exact stack4 (by decide) (by decide)
  · exact above (by decide) (by decide)
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20b810 rfl Mx.unchanged) with [h.bpr]
  · exact stack8 (by decide) (by decide)
  · exact above (by decide) (by decide)
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20b814 rfl Mx.unchanged) with []
  all_goals try first | exact True.intro | (simp [noGuard]; done) | (direct_wide; done)
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20b81e rfl Mx.unchanged) with [h.bpr]
  · exact stack8 (by decide) (by decide)
  · exact above (by decide) (by decide)
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20b822 rfl Mx.unchanged) with [h.len,Form.lea]
  all_goals try first | exact True.intro | (simp [noGuard,Form.lea]; done) | (direct_wide; done)
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20b829 rfl Mx.unchanged)
    with [Direct.UserAlloc.and64Imm32,Direct.UserAlloc.and_value]
  all_goals try first | exact True.intro | (simp [noGuard,Direct.UserAlloc.and64Imm32]; done) | (direct_wide; done)
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20b830 rfl Mx.unchanged) with [h.bpr]
  · exact (stack8 (by decide) (by decide)).mono fun _ => SlotModel.Workspace.input
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20b834 rfl Mx.unchanged) with []
  all_goals try first | exact True.intro | (simp [noGuard]; done) | (direct_wide; done)
  apply AvoidCert.call (Mx.mark _ _ SlotModel.UserAlloc.ip20b837 rfl Mx.unchanged)
    0x205370 0x20b83c (by decide +kernel) rfl (by decide)
  · first | rfl | simp
  all_goals try direct_normalize
  · simp only [h.sp]; exact stack8 (by decide) (by decide)
  · simp only [h.sp]; exact above (by decide) (by decide)
  apply AvoidCert.done
  refine ⟨rfl,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals first | (simp [h.sp,h.bpr,h.len,Direct.UserAlloc.pageUp]; done) | simp [h.sp,h.bpr,h.len,Direct.UserAlloc.pageUp,SlotModel.Form.store32X]

end Kernel.Proofs.Registry.PC.Journal
