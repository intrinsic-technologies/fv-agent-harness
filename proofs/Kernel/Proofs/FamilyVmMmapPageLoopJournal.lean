import Kernel.Proofs.FamilyVmMmapPageSearchJournal

namespace Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
set_option autoImplicit false

theorem test8Zero (af : Bool) (v : BitVec 8) : condHolds 4#4 (testSpec af v v) = (v == 0) := by
  change (v &&& v == 0) = _
  rw [BitVec.and_self]

end Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm

namespace Kernel.Proofs.Registry.PC.Journal
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.Guarantees
open Direct
open Direct.LoaderBoundary (AvoidCert Avoids)
open Direct.UserAlloc (cursor4K)
open SlotModel.UserAlloc (stack8)
open SlotModel.UserAlloc.Vm (PageHead PageCallAt PageFound PageMiss pageStep runStep4K test32Zero test8Zero
  stack4 test32Nonzero)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
set_option pp.structureInstances false
set_option linter.unusedSimpArgs false

variable {u y : View} {q c : Nat}

theorem Checked.Vm.headCall (h : PageHead u q c y)
    (le : (cursor4K q).toNat ≤ 0x103eeefff) :
    Journal.Cert 7 y (PageCallAt u q c y.ram) := by
  have ja (a b : Addr) : condHolds 7#4 (cmpSpec a b) = decide (b.toNat < a.toNat) := PrepParams.cmp_ja a b
  apply AvoidCert.atPc h.pc
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20b860 rfl Mx.unchanged) with [h.bx,h.lim,Form.cmp64]
  all_goals try first | exact True.intro | (simp [noGuard,Form.cmp64]; done) | (direct_wide; done)
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20b863 rfl Mx.unchanged)
    with [Direct.PrepCert.Form.setByteX,Direct.PrepParams.byteWrite]
  all_goals try first | exact True.intro | (simp [noGuard]; done) | (direct_wide; done)
  apply AvoidCert.jcc (Mx.mark _ _ SlotModel.UserAlloc.ip20b867 rfl Mx.unchanged)
    0x20b8d2 0x20b869 (by decide +kernel) rfl (by decide)
  · first | rfl | simp
  direct_normalize
  refine AvoidCert.atPc (pc := 0x20b869) (by simp [StatusFlags.ofRFLAGS_store,ja]; omega) ?_
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20b869 rfl Mx.unchanged)
    with [h.bx,Form.addImm32,Form.add_value,pageStep]
  all_goals try first | exact True.intro | (simp [noGuard,Form.addImm32]; done) | (direct_wide; done)
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20b870 rfl Mx.unchanged) with [h.bp]
  · exact (stack8 (by decide) (by decide)).mono fun _ => SlotModel.Workspace.input
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20b874 rfl Mx.unchanged) with []
  all_goals try first | exact True.intro | (simp [noGuard]; done) | (direct_wide; done)
  apply AvoidCert.call (Mx.mark _ _ SlotModel.UserAlloc.ip20b877 rfl Mx.unchanged)
    0x205370 0x20b87c (by decide +kernel) rfl (by decide)
  · first | rfl | simp
  all_goals try direct_normalize
  · simp only [h.sp]; exact stack8 (by decide) (by decide)
  · simp only [h.sp]; exact above (by decide) (by decide)
  apply AvoidCert.done
  refine ⟨rfl,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals first
    | (simp [h.sp,h.bp,h.bx,h.run,h.size,h.lim,pageStep,Direct.PrepCert.Form.setByteX,
        Direct.PrepParams.byteWrite,X86Proofs.setWidth_mergeGPR8,StatusFlags.ofRFLAGS_store,ja,setccSpec,
        Nat.not_lt.mpr le]; done)
    | simp [h.sp]

theorem Checked.Vm.headMiss (h : PageHead u q c y)
    (gt : 0x103eeefff < (cursor4K q).toNat) :
    Journal.Cert 9 y (PageMiss y) := by
  have ja (a b : Addr) : condHolds 7#4 (cmpSpec a b) = decide (b.toNat < a.toNat) := PrepParams.cmp_ja a b
  apply AvoidCert.atPc h.pc
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20b860 rfl Mx.unchanged) with [h.bx,h.lim,Form.cmp64]
  all_goals try first | exact True.intro | (simp [noGuard,Form.cmp64]; done) | (direct_wide; done)
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20b863 rfl Mx.unchanged)
    with [Direct.PrepCert.Form.setByteX,Direct.PrepParams.byteWrite]
  all_goals try first | exact True.intro | (simp [noGuard]; done) | (direct_wide; done)
  apply AvoidCert.jcc (Mx.mark _ _ SlotModel.UserAlloc.ip20b867 rfl Mx.unchanged)
    0x20b8d2 0x20b869 (by decide +kernel) rfl (by decide)
  · first | rfl | simp
  direct_normalize
  refine AvoidCert.atPc (pc := 0x20b8d2) (by simp [StatusFlags.ofRFLAGS_store,ja]; omega) ?_
  apply AvoidCert.jump (Mx.mark _ _ SlotModel.UserAlloc.ip20b8d2 rfl Mx.unchanged)
    0x20b8db (by decide +kernel) (by decide)
  · first | rfl | simp
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20b8db rfl Mx.unchanged)
    with [Direct.PrepCert.Form.testBytesX,Direct.Form.flagOp]
  all_goals try first | exact True.intro | (simp [noGuard]; done) | (direct_wide; done)
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20b8de rfl Mx.unchanged) with [h.bp]
  · exact (stack8 (by decide) (by decide)).mono fun _ => SlotModel.Workspace.input
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20b8e2 rfl Mx.unchanged) with [h.bp]
  · exact (stack8 (by decide) (by decide)).mono fun _ => SlotModel.Workspace.input
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20b8e6 rfl Mx.unchanged)
    with [h.bp,Direct.Form.load32X,Direct.Form.zeroLoad]
  · exact (stack4 (by decide) (by decide)).mono fun _ => SlotModel.Workspace.input
  apply AvoidCert.jcc32 (Mx.mark _ _ SlotModel.UserAlloc.ip20b8ea rfl Mx.unchanged)
    0x20ba75 0x20b8f0 (by decide +kernel) (by decide) (by decide)
  · first | rfl | simp
  direct_normalize
  refine AvoidCert.atPc (pc := 0x20b8f0) (by simp [StatusFlags.ofRFLAGS_store,test8Zero,ja,gt,setccSpec,
    Direct.PrepCert.Form.setByteX,Direct.PrepParams.byteWrite,X86Proofs.setWidth_mergeGPR8]) ?_
  apply AvoidCert.done
  refine ⟨rfl,?_,?_,?_,?_,?_,rfl⟩
  all_goals simp [h.sp,h.bp,Direct.Form.load32X,Direct.Form.zeroLoad]

theorem Checked.Vm.nextFreeHead (pc : y.pc = 0x20b87c) (ax : y.regs[0] = 0) (sp : y.regs[4] = 0x123fec0)
    (bp : y.regs[5] = 0x123ff10) (bx : y.regs[3] = cursor4K (q+1)) (run : y.regs[13] = bump (c * 4096))
    (size : y.regs[15] = Direct.UserAlloc.pageUp u.regs[2]) (lim : y.regs[14] = 0x103eeefff#64)
    (ne : bump ((c+1) * 4096) ≠ Direct.UserAlloc.pageUp u.regs[2]) :
    Journal.Cert 6 y (fun z => PageHead u (q+1) (c+1) z ∧ z.ram = y.ram) := by
  have jne (a b : Addr) : condHolds 5#4 (cmpSpec a b) = !(a == b) := Direct.neq_branch a b
  apply AvoidCert.atPc pc
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20b87c rfl Mx.unchanged)
    with [run,Form.addImm32,Form.add_value,runStep4K]
  all_goals try first | exact True.intro | (simp [noGuard,Form.addImm32]; done) | (direct_wide; done)
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20b883 rfl Mx.unchanged)
    with [Direct.Form.test32,Direct.PrepMap.test32,ax]
  all_goals try first | exact True.intro | (simp [noGuard]; done) | (direct_wide; done)
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20b885 rfl Mx.unchanged) with [Direct.Form.imm32]
  all_goals try first | exact True.intro | (simp [noGuard]; done) | (direct_wide; done)
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20b88a rfl Mx.unchanged)
    with [Direct.Form.cmov64,Direct.Form.test32,Direct.PrepMap.test32,test32Zero,test32Nonzero,ax,run,runStep4K]
  all_goals try first | exact True.intro | (simp [noGuard,Direct.Form.cmov64]; done) | (direct_wide; done)
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20b88e rfl Mx.unchanged) with [size,Form.cmp64]
  all_goals try first | exact True.intro | (simp [noGuard,Form.cmp64]; done) | (direct_wide; done)
  apply AvoidCert.jcc (Mx.mark _ _ SlotModel.UserAlloc.ip20b891 rfl Mx.unchanged)
    0x20b860 0x20b893 (by decide +kernel) rfl (by decide)
  · first | rfl | simp
  direct_normalize
  apply AvoidCert.done
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_⟩,rfl⟩
  · simp [StatusFlags.ofRFLAGS_store,jne,ne,Direct.Form.cmov64,Direct.Form.test32,Direct.PrepMap.test32,
      test32Zero,test32Nonzero,ax,run,runStep4K]
  all_goals simp [Direct.Form.cmov64,Direct.Form.test32,Direct.PrepMap.test32,test32Zero,Direct.Form.imm32,
    sp,bp,bx,run,size,lim,ax,runStep4K]

theorem Checked.Vm.nextFreeFound (pc : y.pc = 0x20b87c) (ax : y.regs[0] = 0) (sp : y.regs[4] = 0x123fec0)
    (bp : y.regs[5] = 0x123ff10) (bx : y.regs[3] = cursor4K (q+1)) (run : y.regs[13] = bump (c * 4096))
    (size : y.regs[15] = Direct.UserAlloc.pageUp u.regs[2]) (low : y.regs[12].setWidth 8 = 0#8)
    (eq : bump ((c+1) * 4096) = Direct.UserAlloc.pageUp u.regs[2]) :
    Journal.Cert 6 y (fun z => PageFound u (q+1) z ∧ z.ram = y.ram) := by
  have jne (a b : Addr) : condHolds 5#4 (cmpSpec a b) = !(a == b) := Direct.neq_branch a b
  apply AvoidCert.atPc pc
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20b87c rfl Mx.unchanged)
    with [run,Form.addImm32,Form.add_value,runStep4K]
  all_goals try first | exact True.intro | (simp [noGuard,Form.addImm32]; done) | (direct_wide; done)
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20b883 rfl Mx.unchanged)
    with [Direct.Form.test32,Direct.PrepMap.test32,ax]
  all_goals try first | exact True.intro | (simp [noGuard]; done) | (direct_wide; done)
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20b885 rfl Mx.unchanged) with [Direct.Form.imm32]
  all_goals try first | exact True.intro | (simp [noGuard]; done) | (direct_wide; done)
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20b88a rfl Mx.unchanged)
    with [Direct.Form.cmov64,Direct.Form.test32,Direct.PrepMap.test32,test32Zero,test32Nonzero,ax,run,runStep4K]
  all_goals try first | exact True.intro | (simp [noGuard,Direct.Form.cmov64]; done) | (direct_wide; done)
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20b88e rfl Mx.unchanged) with [size,Form.cmp64]
  all_goals try first | exact True.intro | (simp [noGuard,Form.cmp64]; done) | (direct_wide; done)
  apply AvoidCert.jcc (Mx.mark _ _ SlotModel.UserAlloc.ip20b891 rfl Mx.unchanged)
    0x20b860 0x20b893 (by decide +kernel) rfl (by decide)
  · first | rfl | simp
  direct_normalize
  apply AvoidCert.done
  refine ⟨⟨?_,?_,?_,?_,?_,?_⟩,rfl⟩
  · simp [StatusFlags.ofRFLAGS_store,jne,← eq,Direct.Form.cmov64,Direct.Form.test32,Direct.PrepMap.test32,
      test32Zero,test32Nonzero,ax,run,runStep4K]
  all_goals simp [Direct.Form.cmov64,Direct.Form.test32,Direct.PrepMap.test32,test32Zero,Direct.Form.imm32,
    sp,bp,bx,size,low]

theorem Checked.Vm.nextUsedHead (pc : y.pc = 0x20b87c) (ax : y.regs[0] = 1) (sp : y.regs[4] = 0x123fec0)
    (bp : y.regs[5] = 0x123ff10) (bx : y.regs[3] = cursor4K (q+1))
    (size : y.regs[15] = Direct.UserAlloc.pageUp u.regs[2]) (lim : y.regs[14] = 0x103eeefff#64)
    (ne : 0#64 ≠ Direct.UserAlloc.pageUp u.regs[2]) :
    Journal.Cert 6 y (fun z => PageHead u (q+1) 0 z ∧ z.ram = y.ram) := by
  have jne (a b : Addr) : condHolds 5#4 (cmpSpec a b) = !(a == b) := Direct.neq_branch a b
  apply AvoidCert.atPc pc
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20b87c rfl Mx.unchanged)
    with [Form.addImm32,Form.add_value]
  all_goals try first | exact True.intro | (simp [noGuard,Form.addImm32]; done) | (direct_wide; done)
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20b883 rfl Mx.unchanged)
    with [Direct.Form.test32,Direct.PrepMap.test32,ax]
  all_goals try first | exact True.intro | (simp [noGuard]; done) | (direct_wide; done)
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20b885 rfl Mx.unchanged) with [Direct.Form.imm32]
  all_goals try first | exact True.intro | (simp [noGuard]; done) | (direct_wide; done)
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20b88a rfl Mx.unchanged)
    with [Direct.Form.cmov64,Direct.Form.test32,Direct.PrepMap.test32,test32Zero,test32Nonzero,ax]
  all_goals try first | exact True.intro | (simp [noGuard,Direct.Form.cmov64]; done) | (direct_wide; done)
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20b88e rfl Mx.unchanged) with [size,Form.cmp64]
  all_goals try first | exact True.intro | (simp [noGuard,Form.cmp64]; done) | (direct_wide; done)
  apply AvoidCert.jcc (Mx.mark _ _ SlotModel.UserAlloc.ip20b891 rfl Mx.unchanged)
    0x20b860 0x20b893 (by decide +kernel) rfl (by decide)
  · first | rfl | simp
  direct_normalize
  apply AvoidCert.done
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_⟩,rfl⟩
  · simp [StatusFlags.ofRFLAGS_store,jne,ne,Direct.Form.cmov64,Direct.Form.test32,Direct.PrepMap.test32,
      test32Zero,Direct.Form.imm32,ax]
  · simp [sp]
  · simp [bp]
  · simp [bx]
  · simp [Direct.Form.cmov64,Direct.Form.test32,Direct.PrepMap.test32,test32Zero,Direct.Form.imm32,ax,bump]
  · simp [size]
  · simp [lim]

end Kernel.Proofs.Registry.PC.Journal
