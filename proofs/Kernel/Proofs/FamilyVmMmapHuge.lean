import Kernel.Proofs.FamilyVmMmapPro

namespace Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
set_option autoImplicit false

structure MmapHugeAt (u y : View) : Prop where
  pc : y.pc = 0x20b8f0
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

theorem test32Nonzero (af : Bool) (v : BitVec 32) : condHolds 5#4 (testSpec af v v) = !(v == 0) := by
  change (!(v &&& v == 0)) = _
  rw [BitVec.and_self]

end Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm

namespace Kernel.Proofs.Registry.PC.Journal
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.Guarantees
open Direct
open Direct.LoaderBoundary (AvoidCert Avoids)
open SlotModel.UserAlloc (stack8)
open SlotModel.UserAlloc.Vm (fixedOf MmapPro MmapHugeAt test32Zero test32Nonzero)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
set_option pp.structureInstances false
set_option linter.unusedSimpArgs false

variable {u y : View}

theorem Checked.Vm.mmapHighBig (h : MmapPro u y) (hi : u.regs[6] >>> 33 ≠ 0)
    (big : (0x1fffff#64 : Addr).toNat < u.regs[2].toNat) :
    Journal.Cert 3 y (MmapHugeAt u) := by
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
  apply AvoidCert.done
  refine ⟨?_,h.sp,h.bpr,h.addr,h.len,h.fixed,h.frame,h.bx,h.r12,h.r13,h.r14,h.r15,h.bp,h.ret,h.proc⟩
  rw [ja,decide_eq_true big]
  rfl

theorem Checked.Vm.mmapHighSmall (h : MmapPro u y) (hi : u.regs[6] >>> 33 ≠ 0)
    (small : ¬ (0x1fffff#64 : Addr).toNat < u.regs[2].toNat) (fx : fixedOf u.regs[8] ≠ 0) :
    Journal.Cert 5 y (MmapHugeAt u) := by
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
  apply AvoidCert.done
  refine ⟨?_,h.sp,h.bpr,h.addr,h.len,h.fixed,h.frame,h.bx,h.r12,h.r13,h.r14,h.r15,h.bp,h.ret,h.proc⟩
  have hf := h.fixed
  simp only [StatusFlags.ofRFLAGS_store,test32Nonzero,hf]
  simpa using fx

end Kernel.Proofs.Registry.PC.Journal
