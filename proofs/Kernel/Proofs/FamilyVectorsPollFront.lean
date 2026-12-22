import Kernel.Proofs.FamilyVectorsPollNet
import Kernel.Proofs.SlotStackEntry
import Kernel.Proofs.FamilyVectorsPollInvalid

namespace Kernel.Proofs.Direct.SlotModel.StackCopy
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
stack_read Borrow.Poll.prepare
stack_read Borrow.Poll.check_state
stack_read Borrow.Poll.Fetch.loaded
stack_read SysTransition.poll_size
end Kernel.Proofs.Direct.SlotModel.StackCopy

namespace Kernel.Proofs.Direct.SlotModel.Borrow.Poll
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.Direct.SlotModel.StackCopy
open Kernel.Proofs.Direct.ProcessRun (fieldAddr field_nat)
open Kernel.Proofs.Direct.Schedule (procAddr)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {i : Fin 16} {t ret : Addr} {x y z : View}

theorem readEntryK (st : Stack t) (ip : x.pc = 0x208691) (sp : x.regs[4] = t) :
    SCert 17 x (ReadCall t x) := by
  have lo : 0x1220000 ≤ (t-48).toNat := by rw [st.shift48]; have := st.lo; omega
  have hi : (t-48).toNat + 56 ≤ 0x1240000 := by rw [st.shift48]; have := st.hi; omega
  have save : SCert 7 x (Direct.UserCopy.Pushed 0x208691 (t-48) x) :=
    UserCopy.saveAtK saveSites (by decide) ip (by rw [sp,BitVec.sub_add_cancel]) st.saves lo hi
  refine save.bind (m := 9 + 1) fun _ q => ?_
  refine (Local.Kernel.Proofs.Direct.SlotModel.Borrow.Poll.prepare q).bind (m := 1) fun y p => ?_
  have dest : y.sp-8 = t-352 := by
    change y.regs[4]-8 = _
    rw [p.sp]
    simp [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  have slot : t-424+72 = t-352 := by simp [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  have n352 : (t-352).toNat = t.toNat-352 := st.shift352
  refine Rules.callAt ip2086c6 0x205970 0x2086cb (by decide +kernel) rfl (by decide)
    p.pc (by rw [dest]; exact st.callee) (by rw [dest,n352]; have := st.lo; omega)
    (by rw [dest,n352]; have := st.hi; omega) ?_
  rw [dest,p.ram]
  apply SCert.done
  refine ⟨⟨rfl,?_,st.bulk,?_,by decide⟩,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,rfl⟩
  · simp [View.put]
    exact slot.symm
  · rw [slot,word64_at]
  all_goals simp [View.put,p.di,p.si,p.dx,p.cx,p.bx,p.bp,p.r12,p.r13,p.r14,p.r15]

theorem test_eq0 (af : Bool) (v : Addr) : condHolds 4#4 (testSpec af v v) = (v == 0) :=
  Direct.Form.test_equal af v

theorem save_argsK (st : Stack t) (pc : y.pc = 0x20870f) (h : ReadRegs i t x y) :
    SCert 5 y (fun z => z.pc = (if count x = 0 then 0x208867 else 0x208724) ∧
      z.regs = y.regs ∧ z.ram = spill t x y.ram) := by
  have a : t - 8#64 + 0xffffffffffffffc0#64 = t-72#64 := by simp [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  have b : t - 8#64 + 0xffffffffffffffd0#64 = t-56#64 := by simp [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  have c : t - 8#64 + 0xffffffffffffffc8#64 = t-64#64 := by simp [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  have n72 : (t-72#64).toNat = t.toNat-72 := st.down 72 (by decide)
  have n56 : (t-56#64).toNat = t.toNat-56 := st.down 56 (by decide)
  have n64 : (t-64#64).toNat = t.toNat-64 := st.down 64 (by decide)
  have := st.lo
  have := st.hi
  apply SCert.atPc pc
  s_store ip20870f tame (tame_auto ip20870f bool_true_rfl mxField_rfl) with [h.bp,h.r12,a]
  · exact st.inside 72 8 (by decide) (by decide)
  · in_stack [n72]
  s_store ip208713 tame (tame_auto ip208713 bool_true_rfl mxField_rfl) with [h.bp,h.r15,b]
  · exact st.inside 56 8 (by decide) (by decide)
  · in_stack [n56]
  s_store ip208717 tame (tame_auto ip208717 bool_true_rfl mxField_rfl) with [h.bp,h.bx,c]
  · exact st.inside 64 8 (by decide) (by decide)
  · in_stack [n64]
  s_step ip20871b with [h.r13]
  s_jcc32 ip20871e to 0x208867 else 0x208724
  refine .done ⟨?_,rfl,rfl⟩
  simp only [test_eq0,beq_iff_eq] <;> rfl

theorem begin_scanK (st : Stack t) (h : ReadRegs i t x y) (ne : count x ≠ 0)
    (pc : z.pc = 0x208724) (regs : z.regs = y.regs) (mem : z.ram = spill t x y.ram) :
    SCert 4 z (Start i t x y) := by
  have a : t - 8#64 + 0xffffffffffffffb8#64 = t-80#64 := by simp [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  have nz : count x ≠ 0#64 := ne
  have n80 : (t-80#64).toNat = t.toNat-80 := st.down 80 (by decide)
  have := st.lo
  have := st.hi
  apply SCert.atPc pc
  s_step ip208724 with [Direct.PrepCert.Form.xor32X,regs]
  s_step ip208727 with [Direct.PrepCert.Form.xor32X]
  s_store ip20872a tame (tame_auto ip20872a bool_true_rfl mxField_rfl) with [h.bp,h.r13,a]
  · exact st.inside 80 8 (by decide) (by decide)
  · in_stack [n80]
  s_jump ip20872e to 0x20877c
  refine .done ⟨(ite_eq_right ne).symm,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals simp [h.sp,h.bp,h.r13,h.r14,mem,locals,nz]

theorem startK (st : Stack t) (pc : y.pc = 0x20870f) (h : ReadRegs i t x y) :
    SCert (initCost x) y (Start i t x y) := by
  have branch := save_argsK st pc h
  unfold initCost
  by_cases empty : count x = 0
  · rw [ite_eq_left empty] at branch ⊢
    apply branch.bind (m := 1)
    rintro z ⟨ip,regs,mem⟩
    apply SCert.atPc ip
    s_step ip208867 with [Direct.PrepCert.Form.xor32X,regs]
    refine .done ⟨(ite_eq_left empty).symm,?_,?_,fun ne => (ne empty).elim,?_,?_,?_,?_⟩
    all_goals simp [h.sp,h.bp,h.r13,h.r14,mem,locals,empty]
  · rw [ite_eq_right empty] at branch ⊢
    exact branch.bind (m := 4) fun _ q => begin_scanK st h empty q.1 q.2.1 q.2.2

theorem Loaded.scanRetryK (h : Loaded i t ret x y) (st : Stack t) (small : (count x).toNat ≤ 32)
    (parked : memLoad y.ram (fieldAddr i 688) 32 = 2) :
    SCert (2 + initCost x) y (AtScan i t ret x) := by
  have branch := Local.Kernel.Proofs.Direct.SlotModel.Borrow.Poll.check_state h.pc h.r14
  rw [ite_eq_left parked] at branch
  refine branch.bind fun z d => ?_
  have clock : Timed i t y z := by
    refine ⟨d.pc,?_,?_,0,?_⟩
    · rw [d.regs]; exact .refl _ _
    · rw [d.ram]; exact .refl _
    · rw [d.ram,deadlineValue,ite_eq_left parked]
  exact (startK st clock.pc (h.toReadRegs.keep clock.keep)).weaken fun _ init =>
    h.prepared st small clock init

end Kernel.Proofs.Direct.SlotModel.Borrow.Poll
