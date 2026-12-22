import Kernel.Proofs.FamilyVectorIOWriteLoop
import Kernel.Proofs.FamilyVectorIOLoop
import Kernel.Proofs.FamilyVectorIOWriteCopyRun
import Kernel.Proofs.FamilyVectorIOCopyRun
import Kernel.Proofs.SlotStackEntry
import Kernel.Proofs.FamilyVectorIOStack

namespace Kernel.Proofs.Direct.SlotModel.StackCopy
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
stack_read VectorIO.Writev.copyCheck
stack_read VectorIO.Writev.countCheck
stack_read VectorIO.Writev.noVectors
stack_read VectorIO.Writev.loopStart
stack_read VectorIO.Writev.blockTest
stack_read VectorIO.Writev.signTest
stack_read VectorIO.Writev.errorPick
stack_read VectorIO.Writev.finalPick
stack_read VectorIO.Writev.okLow
stack_read VectorIO.Writev.okHigh
stack_read VectorIO.Writev.advance
stack_read VectorIO.Writev.lastCount
stack_read VectorIO.Writev.finish
end Kernel.Proofs.Direct.SlotModel.StackCopy

namespace Kernel.Proofs.Direct.SlotModel.VectorIO.Writev
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.Direct.SlotModel.StackCopy
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option linter.unusedSimpArgs false

variable {i : Fin 16} {t ret q : Addr} {x y : View}

theorem enterK (h : Caller t ret x) (lo : 0x1220000 ≤ t.toNat) (hi : t.toNat + 384 ≤ 0x1240000) :
    SCert 10 x (Framed t x) := by
  have sp : x.regs[4] = t+328+48 := by simpa [BitVec.add_assoc] using h.sp
  have b320 : (t+320).toNat = t.toNat+320 := addr_sum _ 320 (by omega)
  have b328 : (t+328).toNat = t.toNat+328 := addr_sum _ 328 (by omega)
  refine SCert.bind (m := 3) (StackCopy.UserCopy.saveAtK VectorIO.writevSaveSites (by decide) h.pc sp
    h.upper (by omega) (by omega)) ?_
  intro y p
  have pc : y.pc = 0x2029cd := p.pc
  apply SCert.atPc pc
  s_step VectorIO.ip2029cd with [Form.subImm32]
  all_goals try trivial
  s_store VectorIO.ip2029d4 tame (tame_auto VectorIO.ip2029d4 bool_true_rfl mxField_rfl)
    with [p.bp,BitVec.add_assoc]
  · simpa using h.stack.sub 320 8 (by decide)
  · in_stack [b320]
  s_step VectorIO.ip2029d8 with [Form.signed32]
  apply SCert.done
  refine ⟨rfl,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simp [p.sp] <;> bv_omega
  · simpa [BitVec.add_assoc] using p.bp
  · simp [einval]
  · simpa using p.regs 7 (by decide) (by decide)
  · simpa using p.regs 6 (by decide) (by decide)
  · simpa using p.regs 2 (by decide) (by decide)
  · simpa using p.regs 1 (by decide) (by decide)
  · simp [p.mem]
    rw [p.regs 6 (by decide) (by decide)]

theorem toCopyK (h : Caller t ret x) (lo : 0x1220000 ≤ t.toNat) (hi : t.toNat + 384 ≤ 0x1240000)
    (small : x.regs[1].toNat ≤ 16) : SCert 17 x (AtCopy t x) := by
  have off : t + 64#64 - 8#64 = t + 56#64 := by bv_omega
  have b56 : (t+56).toNat = t.toNat+56 := addr_sum _ 56 (by omega)
  refine SCert.bind (m := 7) (enterK h lo hi) ?_
  intro y e
  apply SCert.atPc e.pc
  refine SCert.issue VectorIO.ip2029df rfl trivial (fun _ => InStack.nil)
    (tame_auto VectorIO.ip2029df bool_true_rfl mxField_rfl) fun _ => ?_
  change SCert 6 ⟨0x2029e3,y.regs,(cmpSpec y.regs[1] 16).store y.flags,y.ram⟩ _
  have nb : condHolds 7#4 (cmpSpec x.regs[1] 16#64) = false := notAbove16 _ small
  s_jcc32 VectorIO.ip2029e3 to 0x202a9f else 0x2029e9
  try simp only [StatusFlags.ofRFLAGS_store,e.cnt,nb,notAbove16 _ small,Bool.false_eq_true,
    ite_false]
  s_step VectorIO.ip2029e9 with [e.cnt,nb]
  s_step VectorIO.ip2029ec with []
  s_step VectorIO.ip2029ef with []
  s_step VectorIO.ip2029f3 with [Form.lea,e.bp]
  refine Rules.callAt VectorIO.ip2029fa 0x205970 0x2029ff (by decide +kernel) (by decide) (by decide)
    rfl ?_ ?_ ?_ (.done ?_)
  · simpa [View.sp,View.reg,e.sp,off] using h.stack.sub 56 8 (by decide)
  · simp [View.sp,View.reg,e.sp,off,b56]
    omega
  · simp [View.sp,View.reg,e.sp,off,b56]
    omega
  refine ⟨rfl,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals try simp [View.put,View.sp,View.reg,e.sp,e.bp,e.cnt,e.proc,e.iov,e.r12,e.mem,
    BitVec.add_assoc,off]
  all_goals rfl

theorem callWriteK (h : Head t q y) (stack : Inside Workspace t 384) (entry : Inside Workspace q 16)
    (lo : 0x1220000 ≤ t.toNat) (hi : t.toNat + 384 ≤ 0x1240000) : SCert 5 y (AtWrite t q y) := by
  have off : t + 64#64 - 8#64 = t + 56#64 := by bv_omega
  have back : q + 8#64 + 0xfffffffffffffff8#64 = q := by bv_omega
  have fd : t + 368#64 + 0xffffffffffffffd0#64 = t + 320#64 := by bv_omega
  have b56 : (t+56).toNat = t.toNat+56 := addr_sum _ 56 (by omega)
  apply SCert.atPc h.pc
  s_step VectorIO.ip202a30 with [h.r14,back]
  · simpa [back] using (entry.sub 0 8 (by decide)).mono fun _ => Workspace.input
  s_step VectorIO.ip202a34 with [h.r14]
  · simpa using (entry.sub 8 8 (by decide)).mono fun _ => Workspace.input
  s_step VectorIO.ip202a37 with []
  s_step VectorIO.ip202a3a with [h.bp,fd]
  · simpa using (stack.sub 320 8 (by decide)).mono fun _ => Workspace.input
  refine Rules.callAt VectorIO.ip202a3e 0x202720 0x202a43 (by decide +kernel) (by decide)
    (by decide) rfl ?_ ?_ ?_ (.done ?_)
  · simpa [View.sp,View.reg,h.sp,off] using stack.sub 56 8 (by decide)
  · simp [View.sp,View.reg,h.sp,off,b56]
    omega
  · simp [View.sp,View.reg,h.sp,off,b56]
    omega
  refine ⟨rfl,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals try simp [View.put,View.sp,View.reg,h.sp,h.bp,h.r14,back,fd,off]
  all_goals try rfl
  intro j hj keep
  simp at keep
  simp [View.put,Ne.symm keep.1,Ne.symm keep.2.1,Ne.symm keep.2.2.1,Ne.symm keep.2.2.2.1,
    Ne.symm keep.2.2.2.2]

end Kernel.Proofs.Direct.SlotModel.VectorIO.Writev
