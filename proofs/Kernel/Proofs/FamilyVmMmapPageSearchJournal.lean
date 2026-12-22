import Kernel.Proofs.FamilyVmMmapPageEntryJournal
import Kernel.Proofs.FamilyVmMmapSearchJournal

namespace Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Proofs.Direct.UserAlloc (cursor4K)
set_option autoImplicit false
set_option maxRecDepth 8192

structure PageHead (u : View) (q c : Nat) (y : View) : Prop where
  pc : y.pc = 0x20b860
  sp : y.regs[4] = 0x123fec0
  bp : y.regs[5] = 0x123ff10
  bx : y.regs[3] = cursor4K q
  run : y.regs[13] = bump (c * 4096)
  size : y.regs[15] = Direct.UserAlloc.pageUp u.regs[2]
  lim : y.regs[14] = 0x103eeefff#64

structure PageCallAt (u : View) (q c : Nat) (m : Ram) (z : View) : Prop where
  pc : z.pc = 0x205370
  sp : z.regs[4] = 0x123feb8
  bp : z.regs[5] = 0x123ff10
  di : z.regs[7] = memLoad m 0x123fee0 64
  va : z.regs[6] = cursor4K (q+1)
  bx : z.regs[3] = cursor4K (q+1)
  run : z.regs[13] = bump (c * 4096)
  size : z.regs[15] = Direct.UserAlloc.pageUp u.regs[2]
  lim : z.regs[14] = 0x103eeefff#64
  low : z.regs[12].setWidth 8 = 0#8
  ram : z.ram = memStore m 0x123feb8 (0x20b87c : Addr)

structure PageFound (u : View) (q : Nat) (y : View) : Prop where
  pc : y.pc = 0x20b893
  sp : y.regs[4] = 0x123fec0
  bp : y.regs[5] = 0x123ff10
  bx : y.regs[3] = cursor4K q
  size : y.regs[15] = Direct.UserAlloc.pageUp u.regs[2]
  low : y.regs[12].setWidth 8 = 0#8

structure PageMiss (y z : View) : Prop where
  pc : z.pc = 0x20b8f0
  sp : z.regs[4] = 0x123fec0
  bp : z.regs[5] = 0x123ff10
  len : z.regs[13] = memLoad y.ram 0x123fec8 64
  addr : z.regs[14] = memLoad y.ram 0x123fed0 64
  fixed : z.regs[12] = (memLoad y.ram 0x123fedc 32).setWidth 64
  ram : z.ram = y.ram

theorem pageStep (q : Nat) : cursor4K q + 0x1000#64 = cursor4K (q+1) := by
  change bump (0x100000000 + q * 4096) + bump 0x1000 = bump (0x100000000 + (q+1) * 4096)
  rw [bump_add]
  congr 1
  omega

theorem runStep4K (c : Nat) : bump (c * 4096) + 0x1000#64 = bump ((c+1) * 4096) := by
  simp only [bump]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add,BitVec.toNat_ofNat]
  omega

theorem firstPage : (0x102000000#64 : Addr) = cursor4K 8192 := by decide

theorem tallyOne :
    BitVec.setWidth 64 (BitVec.setWidth 32 (mergeGPR 8 (setccSpec true) 0#64) <<< 12) = (0x1000#64 : Addr) := by
  decide

theorem tallyZero :
    BitVec.setWidth 64 (BitVec.setWidth 32 (mergeGPR 8 (setccSpec false) 0#64) <<< 12) = (0 : Addr) := by
  decide

end Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm

namespace Kernel.Proofs.Registry.PC.Journal
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.Guarantees
open Direct
open Direct.LoaderBoundary (AvoidCert Avoids)
open Direct.UserAlloc (cursor4K)
open SlotModel.UserAlloc (stack8)
open SlotModel.UserAlloc.Vm (PageHead PageCallAt PageFound PageMiss pageStep runStep4K firstPage tallyOne tallyZero test32Zero)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
set_option pp.structureInstances false
set_option linter.unusedSimpArgs false

variable {u y : View} {q c : Nat}

theorem Checked.Vm.firstFound (pc : y.pc = 0x20b83c) (ax : y.regs[0] = 0) (sp : y.regs[4] = 0x123fec0)
    (bp : y.regs[5] = 0x123ff10) (bx : y.regs[3] = 0x102000000)
    (size : y.regs[15] = Direct.UserAlloc.pageUp u.regs[2])
    (eq : (0x1000#64 : Addr) = Direct.UserAlloc.pageUp u.regs[2]) :
    Journal.Cert 8 y (fun z => PageFound u 8192 z ∧ z.ram = y.ram) := by
  have jne (a b : Addr) : condHolds 5#4 (cmpSpec a b) = !(a == b) := Direct.neq_branch a b
  apply AvoidCert.atPc pc
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20b83c rfl Mx.unchanged)
    with [Form.xor32X,Direct.PrepCert.Form.xor32X,BitVec.xor_self]
  all_goals try first | exact True.intro | (simp [noGuard,Form.xor32X]; done) | (direct_wide; done)
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20b83f rfl Mx.unchanged)
    with [Direct.Form.test32,Direct.PrepMap.test32,ax]
  all_goals try first | exact True.intro | (simp [noGuard]; done) | (direct_wide; done)
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20b841 rfl Mx.unchanged)
    with [Direct.PrepCert.Form.setByteX,Direct.PrepParams.byteWrite,test32Zero]
  all_goals try first | exact True.intro | (simp [noGuard]; done) | (direct_wide; done)
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20b845 rfl Mx.unchanged)
    with [Direct.Form.shl32X,Direct.Form.ShiftKind.fixed,Direct.Form.ShiftKind.result,Direct.Form.shl_bits]
  all_goals try first | exact True.intro | (simp [noGuard]; done) | (direct_wide; done)
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20b849 rfl Mx.unchanged) with [size,Form.cmp64]
  all_goals try first | exact True.intro | (simp [noGuard,Form.cmp64]; done) | (direct_wide; done)
  apply AvoidCert.jcc (Mx.mark _ _ SlotModel.UserAlloc.ip20b84c rfl Mx.unchanged)
    0x20b853 0x20b84e (by decide +kernel) rfl (by decide)
  · first | rfl | simp
  direct_normalize
  refine AvoidCert.atPc (pc := 0x20b84e) (by simp [StatusFlags.ofRFLAGS_store,jne,← eq,Direct.PrepParams.byteWrite,Direct.PrepCert.Form.setByteX,test32Zero,Direct.Form.shl32X,Direct.Form.ShiftKind.fixed,Direct.Form.ShiftKind.result,Direct.Form.shl_bits,X86Proofs.setWidth_mergeGPR8,Form.xor32X,tallyOne,tallyZero]) ?_
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20b84e rfl Mx.unchanged)
    with [Form.xor32X,Direct.PrepCert.Form.xor32X,BitVec.xor_self]
  all_goals try first | exact True.intro | (simp [noGuard,Form.xor32X]; done) | (direct_wide; done)
  apply AvoidCert.jump (Mx.mark _ _ SlotModel.UserAlloc.ip20b851 rfl Mx.unchanged)
    0x20b893 (by decide +kernel) (by decide)
  · first | rfl | simp
  apply AvoidCert.done
  refine ⟨⟨rfl,?_,?_,?_,?_,?_⟩,rfl⟩
  · simp [sp]
  · simp [bp]
  · simp [bx,firstPage]
  · simp [size]
  · simp [Form.xor32X]

theorem Checked.Vm.firstFreeNext (pc : y.pc = 0x20b83c) (ax : y.regs[0] = 0) (sp : y.regs[4] = 0x123fec0)
    (bp : y.regs[5] = 0x123ff10) (bx : y.regs[3] = 0x102000000)
    (size : y.regs[15] = Direct.UserAlloc.pageUp u.regs[2])
    (ne : (0x1000#64 : Addr) ≠ Direct.UserAlloc.pageUp u.regs[2]) :
    Journal.Cert 8 y (fun z => PageHead u 8192 1 z ∧ z.ram = y.ram) := by
  have jne (a b : Addr) : condHolds 5#4 (cmpSpec a b) = !(a == b) := Direct.neq_branch a b
  apply AvoidCert.atPc pc
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20b83c rfl Mx.unchanged)
    with [Form.xor32X,Direct.PrepCert.Form.xor32X,BitVec.xor_self]
  all_goals try first | exact True.intro | (simp [noGuard,Form.xor32X]; done) | (direct_wide; done)
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20b83f rfl Mx.unchanged)
    with [Direct.Form.test32,Direct.PrepMap.test32,ax]
  all_goals try first | exact True.intro | (simp [noGuard]; done) | (direct_wide; done)
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20b841 rfl Mx.unchanged)
    with [Direct.PrepCert.Form.setByteX,Direct.PrepParams.byteWrite,test32Zero]
  all_goals try first | exact True.intro | (simp [noGuard]; done) | (direct_wide; done)
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20b845 rfl Mx.unchanged)
    with [Direct.Form.shl32X,Direct.Form.ShiftKind.fixed,Direct.Form.ShiftKind.result,Direct.Form.shl_bits]
  all_goals try first | exact True.intro | (simp [noGuard]; done) | (direct_wide; done)
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20b849 rfl Mx.unchanged) with [size,Form.cmp64]
  all_goals try first | exact True.intro | (simp [noGuard,Form.cmp64]; done) | (direct_wide; done)
  apply AvoidCert.jcc (Mx.mark _ _ SlotModel.UserAlloc.ip20b84c rfl Mx.unchanged)
    0x20b853 0x20b84e (by decide +kernel) rfl (by decide)
  · first | rfl | simp
  direct_normalize
  refine AvoidCert.atPc (pc := 0x20b853) (by simp [StatusFlags.ofRFLAGS_store,jne,ne,Direct.PrepParams.byteWrite,Direct.PrepCert.Form.setByteX,test32Zero,Direct.Form.shl32X,Direct.Form.ShiftKind.fixed,Direct.Form.ShiftKind.result,Direct.Form.shl_bits,X86Proofs.setWidth_mergeGPR8,Form.xor32X,tallyOne,tallyZero]) ?_
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20b853 rfl Mx.unchanged) with [bx,Form.lea]
  all_goals try first | exact True.intro | (simp [noGuard,Form.lea]; done) | (direct_wide; done)
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20b85a rfl Mx.unchanged) with [Direct.Form.nop]
  all_goals try first | exact True.intro | (simp [noGuard,Direct.Form.nop]; done) | (direct_wide; done)
  apply AvoidCert.done
  refine ⟨⟨rfl,?_,?_,?_,?_,?_,?_⟩,rfl⟩
  · simp [Direct.Form.nop,sp]
  · simp [Direct.Form.nop,bp]
  · simp [Direct.Form.nop,bx,firstPage]
  · first | (simp [Direct.Form.nop,ax,Direct.PrepParams.byteWrite,Direct.PrepCert.Form.setByteX,test32Zero,Direct.Form.shl32X,Direct.Form.ShiftKind.fixed,Direct.Form.ShiftKind.result,Direct.Form.shl_bits,X86Proofs.setWidth_mergeGPR8,Form.xor32X,tallyOne,tallyZero]; done) | (simp [Direct.Form.nop,ax,Direct.PrepParams.byteWrite,Direct.PrepCert.Form.setByteX,test32Zero,Direct.Form.shl32X,Direct.Form.ShiftKind.fixed,Direct.Form.ShiftKind.result,Direct.Form.shl_bits,X86Proofs.setWidth_mergeGPR8,Form.xor32X,tallyOne,tallyZero]; decide)
  · simp [Direct.Form.nop,size]
  · simp [Direct.Form.nop,Form.lea,bx]

theorem Checked.Vm.firstUsedNext (pc : y.pc = 0x20b83c) (ax : y.regs[0] = 1) (sp : y.regs[4] = 0x123fec0)
    (bp : y.regs[5] = 0x123ff10) (bx : y.regs[3] = 0x102000000)
    (size : y.regs[15] = Direct.UserAlloc.pageUp u.regs[2])
    (ne : 0#64 ≠ Direct.UserAlloc.pageUp u.regs[2]) :
    Journal.Cert 8 y (fun z => PageHead u 8192 0 z ∧ z.ram = y.ram) := by
  have jne (a b : Addr) : condHolds 5#4 (cmpSpec a b) = !(a == b) := Direct.neq_branch a b
  apply AvoidCert.atPc pc
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20b83c rfl Mx.unchanged)
    with [Form.xor32X,Direct.PrepCert.Form.xor32X,BitVec.xor_self]
  all_goals try first | exact True.intro | (simp [noGuard,Form.xor32X]; done) | (direct_wide; done)
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20b83f rfl Mx.unchanged)
    with [Direct.Form.test32,Direct.PrepMap.test32,ax]
  all_goals try first | exact True.intro | (simp [noGuard]; done) | (direct_wide; done)
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20b841 rfl Mx.unchanged)
    with [Direct.PrepCert.Form.setByteX,Direct.PrepParams.byteWrite,test32Zero]
  all_goals try first | exact True.intro | (simp [noGuard]; done) | (direct_wide; done)
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20b845 rfl Mx.unchanged)
    with [Direct.Form.shl32X,Direct.Form.ShiftKind.fixed,Direct.Form.ShiftKind.result,Direct.Form.shl_bits]
  all_goals try first | exact True.intro | (simp [noGuard]; done) | (direct_wide; done)
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20b849 rfl Mx.unchanged) with [size,Form.cmp64]
  all_goals try first | exact True.intro | (simp [noGuard,Form.cmp64]; done) | (direct_wide; done)
  apply AvoidCert.jcc (Mx.mark _ _ SlotModel.UserAlloc.ip20b84c rfl Mx.unchanged)
    0x20b853 0x20b84e (by decide +kernel) rfl (by decide)
  · first | rfl | simp
  direct_normalize
  refine AvoidCert.atPc (pc := 0x20b853) (by simp [StatusFlags.ofRFLAGS_store,jne,ne,ax,Direct.PrepParams.byteWrite,Direct.PrepCert.Form.setByteX,test32Zero,Direct.Form.shl32X,Direct.Form.ShiftKind.fixed,Direct.Form.ShiftKind.result,Direct.Form.shl_bits,X86Proofs.setWidth_mergeGPR8,Form.xor32X,tallyOne,tallyZero]) ?_
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20b853 rfl Mx.unchanged) with [bx,Form.lea]
  all_goals try first | exact True.intro | (simp [noGuard,Form.lea]; done) | (direct_wide; done)
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20b85a rfl Mx.unchanged) with [Direct.Form.nop]
  all_goals try first | exact True.intro | (simp [noGuard,Direct.Form.nop]; done) | (direct_wide; done)
  apply AvoidCert.done
  refine ⟨⟨rfl,?_,?_,?_,?_,?_,?_⟩,rfl⟩
  · simp [Direct.Form.nop,sp]
  · simp [Direct.Form.nop,bp]
  · simp [Direct.Form.nop,bx,firstPage]
  · first | (simp [Direct.Form.nop,ax,Direct.PrepParams.byteWrite,Direct.PrepCert.Form.setByteX,test32Zero,Direct.Form.shl32X,Direct.Form.ShiftKind.fixed,Direct.Form.ShiftKind.result,Direct.Form.shl_bits,X86Proofs.setWidth_mergeGPR8,Form.xor32X,tallyOne,tallyZero]; done) | (simp [Direct.Form.nop,ax,Direct.PrepParams.byteWrite,Direct.PrepCert.Form.setByteX,test32Zero,Direct.Form.shl32X,Direct.Form.ShiftKind.fixed,Direct.Form.ShiftKind.result,Direct.Form.shl_bits,X86Proofs.setWidth_mergeGPR8,Form.xor32X,tallyOne,tallyZero]; decide)
  · simp [Direct.Form.nop,size]
  · simp [Direct.Form.nop,Form.lea,bx]

end Kernel.Proofs.Registry.PC.Journal
