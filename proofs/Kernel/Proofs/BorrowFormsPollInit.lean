import Kernel.Proofs.BorrowFormsPollDeadline

namespace Kernel.Proofs.Direct.SlotModel.Borrow.Poll
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.Direct.Schedule (procAddr)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

theorem ip20870f : Site 0x20870f (Form.store64 0x4c 4 (.base 5 (.d8 0xc0))) :=
  ⟨Form.store64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide)
    rfl rfl,Form.store64_local _ _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip208713 : Site 0x208713 (Form.store64 0x4c 7 (.base 5 (.d8 0xd0))) :=
  ⟨Form.store64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide)
    rfl rfl,Form.store64_local _ _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip208717 : Site 0x208717 (Form.store64 0x48 3 (.base 5 (.d8 0xc8))) :=
  ⟨Form.store64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide)
    rfl rfl,Form.store64_local _ _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip20871b : Site 0x20871b (Form.test64 0x4d 0xed) :=
  ⟨Form.test64_ok _ _ (by unfold RexWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip20871e : Site 0x20871e (Form.jcc32 4 0x143) :=
  ⟨Form.jcc32_ok _ _,Form.jcc32_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip208724 : Site 0x208724 (Direct.PrepCert.Form.xor32X 0x45 0xe4) :=
  ⟨PrepCert.Form.xor32X_bus _ _ (by unfold RexNoWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip208727 : Site 0x208727 (Direct.PrepCert.Form.xor32X 0x45 0xff) :=
  ⟨PrepCert.Form.xor32X_bus _ _ (by unfold RexNoWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip20872a : Site 0x20872a (Form.store64 0x4c 5 (.base 5 (.d8 0xb8))) :=
  ⟨Form.store64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide)
    rfl rfl,Form.store64_local _ _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip20872e : Site 0x20872e (Form.jmp8 0x4c) :=
  ⟨Form.jmp8_ok _,Form.jmp8_local _,by decide +kernel,by intro s t; rfl⟩

theorem ip208867 : Site 0x208867 (Direct.PrepCert.Form.xor32X 0x45 0xff) :=
  ⟨PrepCert.Form.xor32X_bus _ _ (by unfold RexNoWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

variable {i : Fin 16} {t ret : Addr} {x y z : View} {m n : Ram}

def spill (t : Addr) (x : View) (m : Ram) :=
  memStore (memStore (memStore m (t-72) (timeout x)) (t-56) (bytes x)) (t-64) (buffer x)

def locals (t : Addr) (x : View) (m : Ram) :=
  if count x = 0 then spill t x m else memStore (spill t x m) (t-80) (count x)

def initCost (x : View) := if count x = 0 then 6 else 9

structure Start (i : Fin 16) (t : Addr) (x y z : View) : Prop where
  pc : z.pc = if count x = 0 then 0x20886a else 0x20877c
  sp : z.regs[4] = t-344
  bp : z.regs[5] = t-8
  index : count x ≠ 0 → z.regs[12] = 0
  size : z.regs[13] = count x
  proc : z.regs[14] = procAddr i
  ready : z.regs[15] = 0
  memory : z.ram = locals t x y.ram

theorem save_args (st : Stack t) (pc : y.pc = 0x20870f) (h : ReadRegs i t x y) :
    Cert 5 y (fun z => z.pc = (if count x = 0 then 0x208867 else 0x208724) ∧
      z.regs = y.regs ∧ z.ram = spill t x y.ram) := by
  have a : t - 8#64 + 0xffffffffffffffc0#64 = t-72#64 := by simp [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  have b : t - 8#64 + 0xffffffffffffffd0#64 = t-56#64 := by simp [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  have c : t - 8#64 + 0xffffffffffffffc8#64 = t-64#64 := by simp [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  apply Cert.atPc pc
  slot_step ip20870f with [h.bp,h.r12,a]
  · exact st.inside 72 8 (by decide) (by decide)
  slot_step ip208713 with [h.bp,h.r15,b]
  · exact st.inside 56 8 (by decide) (by decide)
  slot_step ip208717 with [h.bp,h.bx,c]
  · exact st.inside 64 8 (by decide) (by decide)
  slot_step ip20871b with [h.r13]
  refine Cert.jcc32 ip20871e 0x208867 0x208724 (by decide +kernel) rfl (by decide) rfl
    (.done ⟨?_,rfl,rfl⟩)
  simp only [StatusFlags.ofRFLAGS_store,Direct.Form.test_equal,beq_iff_eq]
  rfl

theorem begin_scan (st : Stack t) (h : ReadRegs i t x y) (ne : count x ≠ 0)
    (pc : z.pc = 0x208724) (regs : z.regs = y.regs) (mem : z.ram = spill t x y.ram) :
    Cert 4 z (Start i t x y) := by
  have a : t - 8#64 + 0xffffffffffffffb8#64 = t-80#64 := by simp [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  have nz : count x ≠ 0#64 := ne
  apply Cert.atPc pc
  slot_step ip208724 with [Direct.PrepCert.Form.xor32X,regs]
  slot_step ip208727 with [Direct.PrepCert.Form.xor32X]
  slot_step ip20872a with [h.bp,h.r13,a]
  · exact st.inside 80 8 (by decide) (by decide)
  refine Cert.jump ip20872e 0x20877c (by decide) (by decide) rfl ?_
  refine .done ⟨(ite_eq_right ne).symm,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals simp [h.sp,h.bp,h.r13,h.r14,mem,locals,nz]

theorem start (st : Stack t) (pc : y.pc = 0x20870f) (h : ReadRegs i t x y) :
    Cert (initCost x) y (Start i t x y) := by
  have branch := save_args st pc h
  unfold initCost
  by_cases empty : count x = 0
  · rw [ite_eq_left empty] at branch ⊢
    apply branch.bind (m := 1)
    rintro z ⟨ip,regs,mem⟩
    apply Cert.atPc ip
    slot_step ip208867 with [Direct.PrepCert.Form.xor32X,regs]
    refine .done ⟨(ite_eq_left empty).symm,?_,?_,fun ne => (ne empty).elim,?_,?_,?_,?_⟩
    all_goals simp [h.sp,h.bp,h.r13,h.r14,mem,locals,empty]
  · rw [ite_eq_right empty] at branch ⊢
    exact branch.bind (m := 4) fun _ q => begin_scan st h empty q.1 q.2.1 q.2.2

def apartLocals (t p : Addr) := ¬ Window (t.toNat-80) 32 p

theorem Stack.local_store (st : Stack t) (fr : Frame (apartLocals t) m n)
    (k : Nat) (lo : 56 ≤ k) (hi : k ≤ 80) (v : Addr) :
    Frame (apartLocals t) m (memStore n (t-bump k) v) := by
  have a := st.down k (by omega)
  have := st.lo
  have := st.hi
  refine Frame.afterWrite _ _ _ fr (by omega) ?_
  intro p hp
  unfold apartLocals Window at hp
  omega

theorem Stack.locals_frame (st : Stack t) (x : View) (m : Ram) :
    Frame (apartLocals t) m (locals t x m) := by
  have h : Frame (apartLocals t) m (spill t x m) :=
    st.local_store (st.local_store (st.local_store (.refl _) 72 (by decide) (by decide) _)
      56 (by decide) (by decide) _) 64 (by decide) (by decide) _
  unfold locals
  split
  · exact h
  · exact st.local_store h 80 (by decide) (by decide) _

end Kernel.Proofs.Direct.SlotModel.Borrow.Poll
