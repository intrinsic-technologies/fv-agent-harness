import Kernel.Proofs.UserInstrFarReturnsIretCode
import Kernel.Proofs.UserInstrFarReturnsIretTail

namespace Kernel.Proofs.Direct.UserInstr.Iret
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Statement
open scoped X86.Machine.Hardware X86.Runtime.Syntax
open Branch GroupFive UserAccess
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false
set_option linter.unusedSimpArgs false

def userFlags (old saved : Addr) (w : Int) : Addr :=
  let f := RFLAGS_Type.setCF old (RFLAGS_Type.CF saved)
  let f := RFLAGS_Type.setPF f (RFLAGS_Type.PF saved)
  let f := RFLAGS_Type.setAF f (RFLAGS_Type.AF saved)
  let f := RFLAGS_Type.setZF f (RFLAGS_Type.ZF saved)
  let f := RFLAGS_Type.setSF f (RFLAGS_Type.SF saved)
  let f := RFLAGS_Type.setTF f (RFLAGS_Type.TF saved)
  let f := RFLAGS_Type.setDF f (RFLAGS_Type.DF saved)
  let f := RFLAGS_Type.setOF f (RFLAGS_Type.OF saved)
  let f := RFLAGS_Type.setNT f (RFLAGS_Type.NT saved)
  if w != 16 then
    RFLAGS_Type.setID (RFLAGS_Type.setAC (RFLAGS_Type.setRF f (RFLAGS_Type.RF saved))
      (RFLAGS_Type.AC saved)) (RFLAGS_Type.ID saved)
  else f

theorem userFlags_keep (old saved : Addr) (w : Int) (k : Nat)
    (hk : k = 9 ∨ k = 12 ∨ k = 13 ∨ k = 17) :
    (userFlags old saved w).getLsbD k = old.getLsbD k := by
  rcases hk with rfl | rfl | rfl | rfl
  all_goals
    unfold userFlags
    simp only [RFLAGS_Type.setCF,RFLAGS_Type.setPF,RFLAGS_Type.setAF,RFLAGS_Type.setZF,
      RFLAGS_Type.setSF,RFLAGS_Type.setTF,RFLAGS_Type.setDF,RFLAGS_Type.setOF,
      RFLAGS_Type.setNT,RFLAGS_Type.setRF,RFLAGS_Type.setAC,RFLAGS_Type.setID]
    split <;> simp (disch := decide) only [getLsbD_setSlice_one]

theorem userFlags_safe (old saved : Addr) (w : Int) : SafeFlags old (userFlags old saved w) := by
  constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro j hj
  all_goals
    rw [BitVec.getLsbD_extractLsb',BitVec.getLsbD_extractLsb',
      userFlags_keep _ _ _ _ (by omega)]

def landed (t : BusCpu) (w : Int) (flags rip sp : Addr) : BusCpu :=
  (Operand.reg 4 : Operand 64).write
    {farJumped {t with RFLAGS := userFlags t.RFLAGS flags w} rip with SS := Selector.stackCache t.SS} sp

variable {t t2 t3 : BusCpu}

variable [inst : Bindings] {i : Fin 16}

theorem stackFault {sel : Segment_Selector} {cpl : Int} {flags : Addr} {k : BitVec 32}
    (h : (Load_Stack_Segment sel t.SS cpl flags true).run t = (.error (Selector.fault k),t2)) :
    (Iret_Load_Stack_Segment sel cpl flags).run t = (.error (Selector.fault k),t2) := by
  unfold Iret_Load_Stack_Segment
  spec_bind_with (get_run t)
  refine specM_bind_run_error _ _
    (Eq.trans (tryCatch_error (e := Selector.fault k) (t := t2) _ _ ?_) ?_)
  · spec_bind_with (get_run t)
    exact specM_bind_run_error _ _ h
  · rfl

theorem shadow3 (hw : UserState.Hardware inst i t) :
    (CET.Is_Shadow_Stack_Enabled 3).run t = (.ok false,t) := by
  have limits : 0 ≤ t.CPL ∧ t.CPL ≤ 3 := by rw [hw.cpl]; decide
  have cet : Prelude.CR4.ControlFlowEnforcementDisabled t.CR4 := by
    rw [hw.machine.cr4]; exact ⟨rfl⟩
  have h := isShadowStackEnabled_run_of_cet t limits cet
  rw [hw.cpl] at h
  exact h

set_option hygiene false in
local macro "accept_prefix" : tactic =>
  `(tactic| (
    unfold Iret_Protected_Or_IA32e_Mode
    spec_bind_with m
    spec_bind_rfl
    spec_bind_rfl
    spec_bind_with (csRun_pass (sel := 0x2b) hw.cpl rfl (by decide))
    spec_bind_with (get_run t)
    spec_bind_with load
    spec_bind_with (liftM_run_of_ok (show Is_Code_Segment RunNmi.ucs = .ok true from rfl)
      (DescriptorRead.afterLinear t))
    spec_bind_with (liftM_run_of_ok (show Is_Valid_Code_Segment RunNmi.ucs 3 = .ok true from rfl)
      (DescriptorRead.afterLinear t))
    spec_bind_with (show (Segment_Descriptor.L.partial RunNmi.ucs.descriptor :
      Walk.Action (BitVec 1)).run (DescriptorRead.afterLinear t) =
        (.ok 1,DescriptorRead.afterLinear t) from rfl)
    spec_bind_with (show (Segment_Descriptor.D.partial RunNmi.ucs.descriptor :
      Walk.Action (BitVec 1)).run (DescriptorRead.afterLinear t) =
        (.ok 0,DescriptorRead.afterLinear t) from rfl)
    spec_bind_with (show (Segment_Descriptor.P.partial RunNmi.ucs.descriptor :
      Walk.Action (BitVec 1)).run (DescriptorRead.afterLinear t) =
        (.ok 1,DescriptorRead.afterLinear t) from rfl)
    spec_bind_with (RunNmi.ucs_mode (DescriptorRead.afterLinear t) hu.machine.lma)
    spec_bind_with (UserFault.fred hu.machine)
    spec_bind_with (Selector.user_get hu.cpl)
    spec_bind_with (Selector.user_get hu.cpl)
    spec_bind_with (shadow3 hu)
    spec_bind_rfl
    spec_bind_with (shadow3 hu)
    spec_bind_rfl
    spec_bind_with (get_run (DescriptorRead.afterLinear t))))

set_option hygiene false in
local macro "accept_stack" : tactic =>
  `(tactic| (
    spec_bind_with tail
    spec_bind_with (zext_run width' sp t2)
    rcases Selector.null_cases ss with hn | hn
    all_goals
      spec_bind_with (liftM_run_of_ok hn t2)))

variable {w : Int} {a rip : Addr} {flags : Addr}

theorem acceptPair (hw : UserState.Hardware inst i t) (width : w = 16 ∨ w = 32 ∨ w = 64)
    (load : (Load_Segment_Descriptor 0x2b t.CS false).run t =
      (.ok RunNmi.ucs,DescriptorRead.afterLinear t)) {e : Prefix.Error}
    (tail : (Emulate_Buffered_Stack_Return_Target_Pair .IRET_Stack w t.SS a RunNmi.ucs rip).run
      (DescriptorRead.afterLinear t) = (.error e,t2)) :
    (Iret_Protected_Or_IA32e_Mode w 0x2b rip flags a).run t = (.error e,t2) := by
  have m := in64BitMode_of_flatCode64 hw.flat hw.machine.lma
  have hu : UserState.Hardware inst i (DescriptorRead.afterLinear t) := hw.afterLinear
  rcases width with rfl | rfl | rfl
  all_goals
    accept_prefix
    exact specM_bind_run_error _ _ tail

theorem acceptStack (hw : UserState.Hardware inst i t) (width : w = 16 ∨ w = 32 ∨ w = 64)
    (load : (Load_Segment_Descriptor 0x2b t.CS false).run t =
      (.ok RunNmi.ucs,DescriptorRead.afterLinear t)) {sp : Runtime.Bits w} {ss : BitVec 16}
    {after : Addr} {e : Prefix.Error}
    (tail : (Emulate_Buffered_Stack_Return_Target_Pair .IRET_Stack w t.SS a RunNmi.ucs rip).run
      (DescriptorRead.afterLinear t) = (.ok (sp,ss,after),t2))
    (load2 : (Iret_Load_Stack_Segment ss 3 flags).run t2 = (.error e,t3)) :
    (Iret_Protected_Or_IA32e_Mode w 0x2b rip flags a).run t = (.error e,t3) := by
  have m := in64BitMode_of_flatCode64 hw.flat hw.machine.lma
  have hu : UserState.Hardware inst i (DescriptorRead.afterLinear t) := hw.afterLinear
  have width' := width
  rcases width with rfl | rfl | rfl
  all_goals
    accept_prefix
    accept_stack
    all_goals
      exact specM_bind_run_error _ _ load2

theorem acceptTarget (hw : UserState.Hardware inst i t) (width : w = 16 ∨ w = 32 ∨ w = 64)
    (load : (Load_Segment_Descriptor 0x2b t.CS false).run t =
      (.ok RunNmi.ucs,DescriptorRead.afterLinear t)) {sp : Runtime.Bits w} {ss : BitVec 16}
    {after : Addr} {nss : Segment}
    (tail : (Emulate_Buffered_Stack_Return_Target_Pair .IRET_Stack w t.SS a RunNmi.ucs rip).run
      (DescriptorRead.afterLinear t) = (.ok (sp,ss,after),t2))
    (load2 : (Iret_Load_Stack_Segment ss 3 flags).run t2 = (.ok nss,t3))
    (cr4 : t3.CR4 = 0x620#64) (can : UserAccess.canonical48 rip = false) :
    (Iret_Protected_Or_IA32e_Mode w 0x2b rip flags a).run t = (.error (Selector.fault 0),t3) := by
  have m := in64BitMode_of_flatCode64 hw.flat hw.machine.lma
  have hu : UserState.Hardware inst i (DescriptorRead.afterLinear t) := hw.afterLinear
  have tc := targetCheck (t := t3) cr4 rip
  simp only [can,Bool.false_eq_true,↓reduceIte] at tc
  have width' := width
  rcases width with rfl | rfl | rfl
  all_goals
    accept_prefix
    accept_stack
    all_goals
      spec_bind_with load2
      exact specM_bind_run_error _ _ tc

theorem acceptDone (hw : UserState.Hardware inst i t) (width : w = 16 ∨ w = 32 ∨ w = 64)
    (load : (Load_Segment_Descriptor 0x2b t.CS false).run t =
      (.ok RunNmi.ucs,DescriptorRead.afterLinear t)) {sp : Runtime.Bits w} {ss : BitVec 16}
    {after : Addr}
    (tail : (Emulate_Buffered_Stack_Return_Target_Pair .IRET_Stack w t.SS a RunNmi.ucs rip).run
      (DescriptorRead.afterLinear t) = (.ok (sp,ss,after),t2))
    (h3 : UserState.Hardware inst i t3)
    (load2 : (Iret_Load_Stack_Segment ss 3 flags).run t2 = (.ok (Selector.stackCache t3.SS),t3))
    (iopl : t3.RFLAGS.extractLsb' 12 2 = 0) (can : UserAccess.canonical48 rip = true) :
    (Iret_Protected_Or_IA32e_Mode w 0x2b rip flags a).run t =
      (.ok (),landed t3 w flags rip (zext sp)) := by
  have m := in64BitMode_of_flatCode64 hw.flat hw.machine.lma
  have hu : UserState.Hardware inst i (DescriptorRead.afterLinear t) := hw.afterLinear
  have tc := targetCheck (t := t3) h3.machine.cr4 rip
  simp only [can,↓reduceIte] at tc
  have io : (RFLAGS.IOPL : Walk.Action (BitVec 2)).run t3 = (.ok 0,t3) := by
    change (Except.ok (t3.RFLAGS.extractLsb' 12 2),t3) = _
    rw [iopl]
  have far (f : Addr) : (Branch_Far RunNmi.ucs rip).run {t3 with RFLAGS := f} =
      (.ok (),farJumped {t3 with RFLAGS := f} rip) := by
    refine (RunNmi.branch {t3 with RFLAGS := f} RunNmi.ucs rip
      (Walk.supported h3.machine.cr0).toProtectedModePaging h3.machine.lma).trans ?_
    have eq : Runtime.Unsigned (Segment_Selector.RPL RunNmi.ucs.selector) =
        ({t3 with RFLAGS := f} : BusCpu).CPL := h3.cpl.symm
    rw [eq]
    rfl
  have width' := width
  rcases width with rfl | rfl | rfl
  all_goals
    accept_prefix
    accept_stack
    all_goals
      spec_bind_with load2
      spec_bind_with tc
      spec_bind_with (show (Segment_Descriptor.A.partial RunNmi.ucs.descriptor :
        Walk.Action (BitVec 1)).run t3 = (.ok 1,t3) from rfl)
      spec_bind_with (Selector.user_get h3.cpl)
      spec_bind_with io
      repeat spec_bind_rfl
      spec_bind_with (far _)
      spec_bind_rfl
      spec_bind_with (rspWrite_run _ _)
      rfl

end Kernel.Proofs.Direct.UserInstr.Iret
