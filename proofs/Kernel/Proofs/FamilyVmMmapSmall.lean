import Kernel.Proofs.FamilyVmMmapHugeCall

namespace Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
set_option autoImplicit false

structure FixedCall (u : View) (m : Ram) (z : View) : Prop where
  pc : z.pc = 0x205520
  sp : z.regs[4] = 0x123feb8
  proc : z.regs[7] = u.regs[7]
  va : z.regs[6] = u.regs[6]
  size : z.regs[2] = Direct.UserAlloc.pageUp u.regs[2]
  r13 : z.regs[13] = Direct.UserAlloc.pageUp u.regs[2]
  r14 : z.regs[14] = u.regs[6]
  bp : z.regs[5] = 0x123ff10
  ram : z.ram = memStore m 0x123feb8 (0x20b7b3 : Addr)

end Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm

namespace Kernel.Proofs.Registry.PC.Journal
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.Guarantees
open Direct
open Direct.LoaderBoundary (AvoidCert Avoids)
open SlotModel.UserAlloc (stack8)
open SlotModel.UserAlloc.Vm (fixedOf MmapPro FixedCall test32Zero shlZero)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
set_option pp.structureInstances false
set_option linter.unusedSimpArgs false

variable {u y : View}

theorem Checked.Vm.fixedUnmapCall (h : MmapPro u y) (low : u.regs[6] >>> 33 = 0)
    (fx : fixedOf u.regs[8] ≠ 0) (al : u.regs[6] <<< 52 = 0)
    (inside : ¬ (0xfffffffefc110000#64 + u.regs[6]).toNat < (0xfffffffffe110000#64 : Addr).toNat)
    (fits : ¬ (0x102000000#64 - u.regs[6] + 0x1ef0000#64).toNat < u.regs[2].toNat) :
    Journal.Cert 23 y (FixedCall u y.ram) := by
  have cmp (a b : Addr) : condHolds 2#4 (cmpSpec a b) = decide (a.toNat < b.toNat) := rfl
  have jf : condHolds 5#4 (StatusFlags.ofRFLAGS y.flags) = false := by rw [h.high,low]; rfl
  apply AvoidCert.atPc h.pc
  apply AvoidCert.jcc32 (Mx.mark _ _ SlotModel.UserAlloc.ip20b735 rfl Mx.unchanged)
    0x20b7f6 0x20b73b (by decide +kernel) (by decide) (by decide)
  · first | rfl | simp
  direct_normalize
  refine AvoidCert.atPc (pc := 0x20b73b) (by rw [jf]; rfl) ?_
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20b73b rfl Mx.unchanged)
    with [Direct.Form.test32X,Direct.PrepMap.test32X]
  all_goals try first | exact True.intro | (simp [noGuard]; done) | (direct_wide; done)
  apply AvoidCert.jcc32 (Mx.mark _ _ SlotModel.UserAlloc.ip20b73e rfl Mx.unchanged)
    0x20b7f6 0x20b744 (by decide +kernel) (by decide) (by decide)
  · first | rfl | simp
  direct_normalize
  have hf := h.fixed
  refine AvoidCert.atPc (pc := 0x20b744)
    (by simp only [StatusFlags.ofRFLAGS_store,test32Zero,hf]; simpa using fx) ?_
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
  refine AvoidCert.atPc (pc := 0x20b796) (by rw [cmp,decide_eq_false fits]; rfl) ?_
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20b796 rfl Mx.unchanged)
    with [h.len,Form.addImm32,Form.add_value]
  all_goals try first | exact True.intro | (simp [noGuard,Form.addImm32]; done) | (direct_wide; done)
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20b79d rfl Mx.unchanged)
    with [Direct.UserAlloc.and64Imm32,Direct.UserAlloc.and_value]
  all_goals try first | exact True.intro | (simp [noGuard,Direct.UserAlloc.and64Imm32]; done) | (direct_wide; done)
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20b7a4 rfl Mx.unchanged) with [h.bpr]
  · exact (stack8 (by decide) (by decide)).mono fun _ => SlotModel.Workspace.input
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20b7a8 rfl Mx.unchanged) with [h.addr]
  all_goals try first | exact True.intro | (simp [noGuard]; done) | (direct_wide; done)
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20b7ab rfl Mx.unchanged) with []
  all_goals try first | exact True.intro | (simp [noGuard]; done) | (direct_wide; done)
  apply AvoidCert.call (Mx.mark _ _ SlotModel.UserAlloc.ip20b7ae rfl Mx.unchanged)
    0x205520 0x20b7b3 (by decide +kernel) rfl (by decide)
  · first | rfl | simp
  all_goals try direct_normalize
  · simp only [h.sp]; exact stack8 (by decide) (by decide)
  · simp only [h.sp]; exact above (by decide) (by decide)
  apply AvoidCert.done
  refine ⟨rfl,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simp [h.sp]
  · simpa using h.proc
  · simp [h.addr]
  · simp [Direct.UserAlloc.pageUp]
  · simp [Direct.UserAlloc.pageUp]
  · simpa using h.addr
  · simpa using h.bpr
  · simp [h.sp]

end Kernel.Proofs.Registry.PC.Journal
