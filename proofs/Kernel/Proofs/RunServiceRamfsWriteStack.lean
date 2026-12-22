import Kernel.Proofs.SlotStackEntry
import Kernel.Proofs.ColdGuardRngWriteChunk
import Kernel.Proofs.ColdGuardRngWriteCopyArgs
import Kernel.Proofs.ColdGuardRngWriteEntry
import Kernel.Proofs.ColdGuardRngWriteGap
import Kernel.Proofs.ColdGuardRngWriteGapArgs
import Kernel.Proofs.ColdGuardRngWriteInspect
import Kernel.Proofs.ColdGuardRngWriteLimit
import Kernel.Proofs.ColdGuardRngWriteResume
import Kernel.Proofs.ColdGuardRngWriteReturn
import Kernel.Proofs.ColdGuardRngWriteStack
import Kernel.Proofs.ColdGuardRngWriteStart

set_option maxRecDepth 100000

namespace Kernel.Proofs.Direct.SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.ColdGuardWrite
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open _root_.Kernel.Proofs.Direct.FsRun _root_.Kernel.Proofs.KernelObjects.Ramfs
open _root_.Kernel.Proofs.Direct.SlotModel.ColdGuardWrite
open _root_.Kernel.Proofs.Direct.SlotModel.StackCopy
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxHeartbeats 400000

variable {w : InitialWorld} {x y : View} {s : Addr} {i : Nat}

theorem push (pc : x.pc = 0x203470) (sp : x.regs[4] = s+136) (st : Stack s) :
    SCert 9 x (Pushed x s) := by
  have lo := st.lo
  have hi := st.hi
  apply SCert.atPc pc
  s_store ip203470 tame (tame_pc (by decide) mxField_rfl) with [sp,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  · exact st.area.sub 128 8 (by decide)
  · in_stack [sp,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  s_step ip203471 with [BitVec.add_assoc]
  s_store ip203474 tame (tame_auto ip203474 bool_true_rfl mxField_rfl) with [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  · exact st.area.sub 120 8 (by decide)
  · in_stack [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  s_store ip203476 tame (tame_auto ip203476 bool_true_rfl mxField_rfl) with [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  · exact st.area.sub 112 8 (by decide)
  · in_stack [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  s_store ip203478 tame (tame_auto ip203478 bool_true_rfl mxField_rfl) with [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  · exact st.area.sub 104 8 (by decide)
  · in_stack [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  s_store ip20347a tame (tame_auto ip20347a bool_true_rfl mxField_rfl) with [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  · exact st.area.sub 96 8 (by decide)
  · in_stack [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  s_store ip20347c tame (tame_auto ip20347c bool_true_rfl mxField_rfl) with [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  · exact st.area.sub 88 8 (by decide)
  · in_stack [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  s_step ip20347d with [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  s_store ip203481 tame (tame_auto ip203481 bool_true_rfl mxField_rfl) with [BitVec.add_assoc]
  · exact st.area.sub 32 8 (by decide)
  · in_stack [BitVec.add_assoc]
  apply SCert.done
  refine ⟨rfl,?_,?_,?_,rfl⟩
  · simp
  · simp
  · intro j hj free
    simp at free
    simp [Ne.symm free.1,Ne.symm free.2]

theorem compareSize (st : Stack s) (hi : i < 256) (h : Limited x s y)
    (room : x.regs[6].toNat + x.regs[1].toNat ≤ 0x800000)
    (arg : x.regs[7].setWidth 32 = BitVec.ofNat 32 i) :
    SCert 6 y (Compared x s i) := by
  have lo := st.lo
  have top := st.hi
  have idx := (congrArg (fun r : Addr => r.setWidth 32) h.di).trans arg
  have rd : memLoad (memStore y.ram (s+80#64) (BitVec.ofNat 64 (8296*i)))
      (inodeAddr i + 8#64) 64 = inoSize x.ram i := by
    rw [h.ram]; exact initial_size x st hi
  apply SCert.atPc (h.pc.trans (ite_eq_right (Nat.not_lt_of_le room)))
  s_step ip2034b9 with []
  s_step ip2034bb with [Direct.FsRecovery.Inode.scale hi idx]
  s_store ip2034c2 tame (tame_auto ip2034c2 bool_true_rfl mxField_rfl) with [h.bp,BitVec.add_assoc]
  · exact st.area.sub 80 8 (by decide)
  · in_stack [h.bp,BitVec.add_assoc]
  s_step ip2034c6 with [Direct.FsRecovery.Inode.size_ea,rd]
  · exact ((Direct.FsRecovery.Inode.inode hi).sub 8 8 (by decide)).mono fun _ => .inl
  s_step ip2034cd with [h.bx]
  refine Rules.jcc ip2034d0 0x20353f 0x2034d2 (by decide +kernel) rfl (by decide) rfl ?_
  simp only [StatusFlags.ofRFLAGS_store,PrepParams.cmp_jae,decide_eq_true_eq]
  refine .done ⟨⟨?_,?_,?_,?_,?_⟩,rfl,?_,?_⟩
  · simpa using h.sp
  · simpa using h.bp
  · simpa using h.bx
  · simpa using h.r14
  · intro j hj high
    simpa (disch := omega) using h.upper j hj high
  · simp [bump,fileEnd]
  · first | (rw [h.ram]; rfl) | simp [h.ram,initial]

theorem prepare (h : GapExit w x s i y) (st : Stack s) (layout : LayoutWord y.ram) :
    SCert 13 y (fun z => z.pc = 0x2035cb ∧ LoopRegs x s 0 z ∧ z.ram = setup y.ram x s i) := by
  have lo := st.lo
  have top := st.hi
  have scale : memLoad y.ram (s+80#64) 64 = BitVec.ofNat 64 (8296*i) := h.base st
  have read := layout_read st layout (inodeAddr i + 8#64)
  have select := selectWords _ read
  apply SCert.atPc h.pc
  s_step ip20353f with [h.bp,BitVec.add_assoc,scale]
  · exact st.inputs.sub 80 8 (by decide)
  s_step ip203543 with [Direct.FsRecovery.Inode.size_ea]
  s_store ip20354a tame (tame_auto ip20354a bool_true_rfl mxField_rfl) with [h.bp,BitVec.add_assoc]
  · exact st.area.sub 48 8 (by decide)
  · in_stack [h.bp,BitVec.add_assoc]
  s_step ip20354e with []
  · refine ⟨by decide,by decide,fun p a b => Records.input ?_⟩
    change 0x20d008 ≤ p.toNat at a
    change p.toNat < 0x20d008+8 at b
    unfold Records
    omega
  s_step ip203555 with []
  s_step ip203559 with [Direct.IngressFilter.cmpRax]
  s_step ip20355f with []
  s_step ip203565 with [select]
  s_step ip203569 with [Direct.PrepCert.Form.xor32X]
  s_store ip20356c tame (tame_auto ip20356c bool_true_rfl mxField_rfl) with [h.bp,h.bx,BitVec.add_assoc]
  · exact st.area.sub 64 8 (by decide)
  · in_stack [h.bp,h.bx,BitVec.add_assoc]
  s_store ip203570 tame (tame_auto ip203570 bool_true_rfl mxField_rfl) with [h.bp,h.r14,BitVec.add_assoc]
  · exact st.area.sub 72 8 (by decide)
  · in_stack [h.bp,h.r14,BitVec.add_assoc]
  s_store ip203574 tame (tame_auto ip203574 bool_true_rfl mxField_rfl) with [h.bp,BitVec.add_assoc]
  · exact st.area.sub 24 8 (by decide)
  · in_stack [h.bp,BitVec.add_assoc]
  refine Rules.jump ip203578 0x2035cb (by decide +kernel) (by decide) rfl bool_true_rfl ?_
  refine .done ⟨rfl,⟨⟨?_,?_,?_,?_,?_⟩,?_,?_⟩,?_⟩
  · simpa using h.sp
  · simpa using h.bp
  · simpa using h.bx
  · simpa using h.r14
  · intro j hj high
    simpa (disch := omega) using h.upper j hj high
  · simp [bump]
  · first | (simp; done) | simp [select]
  · first | rfl | simp [setup,select]

end Kernel.Proofs.Direct.SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.ColdGuardWrite

namespace Kernel.Proofs.Direct.SlotModel.StackCopy
stack_read ColdGuardWrite.push
stack_read ColdGuardWrite.testLength
stack_read ColdGuardWrite.empty
stack_read ColdGuardWrite.testPosition
stack_read ColdGuardWrite.testRoom
stack_read ColdGuardWrite.restore
stack_read ColdGuardWrite.check
stack_read ColdGuardWrite.emptyWrite
stack_read ColdGuardWrite.entry
stack_read ColdGuardWrite.compareSize
stack_read ColdGuardWrite.maskSize
stack_read ColdGuardWrite.locateGap
stack_read ColdGuardWrite.boundGap
stack_read ColdGuardWrite.fillArgs
stack_read ColdGuardWrite.inspect
stack_read ColdGuardWrite.prepare
stack_read ColdGuardWrite.startLoop
stack_read ColdGuardWrite.loop_test
stack_read ColdGuardWrite.sizeChunk
stack_read ColdGuardWrite.lookup
stack_read ColdGuardWrite.chunk
stack_read ColdGuardWrite.copyArgs
stack_read ColdGuardWrite.advance
stack_read ColdGuardWrite.failed
end Kernel.Proofs.Direct.SlotModel.StackCopy
