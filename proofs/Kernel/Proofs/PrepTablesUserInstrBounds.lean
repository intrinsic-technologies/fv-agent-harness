import Kernel.Proofs.PrepTablesUserInstrGdt

namespace Kernel.Proofs.Direct.UserInstr.Selector
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Statement DescriptorRead
open scoped X86.Machine.Hardware

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

def errorCode (sel : Segment_Selector) : Selector_Error_Code :=
  (Get_Error_Code_From_Selector sel).toOption.getD 0

theorem code (sel : Segment_Selector) :
    Get_Error_Code_From_Selector sel = .ok (errorCode sel) := rfl

def gp (sel : Segment_Selector) : Prefix.Error :=
  .raised (.Exception_Info ⟨GP_Exception,0,errorCode sel⟩)

theorem local_cases (sel : Segment_Selector) :
    Is_Local_Segment_Selector sel = .ok true ∨ Is_Local_Segment_Selector sel = .ok false := by
  rw [isLocal]
  cases (Segment_Selector.TI sel == 1)
  · exact .inr rfl
  · exact .inl rfl

theorem null_cases (sel : Segment_Selector) :
    Is_Null_Segment_Selector sel = .ok true ∨ Is_Null_Segment_Selector sel = .ok false := by
  rw [isNull]
  cases ((Segment_Selector.Index sel == 0) && (Segment_Selector.TI sel == 0))
  · exact .inr rfl
  · exact .inl rfl

variable [inst : Bindings] {i : Fin 16} {s : BusCpu} {sel : Segment_Selector}

omit inst in
theorem invalid_ldt (h : s.LDTR = mkNullSeg false) :
    (Runtime.readInitialized s.LDTR.descriptor_valid : Walk.Action Bool).run s =
      (.ok false,s) := by
  rw [h]
  rfl

theorem local_address (h : s.LDTR = mkNullSeg false)
    (ldt : Is_Local_Segment_Selector sel = .ok true) :
    (Calculate_And_Check_Descriptor_Linear_Address sel false false).run s =
      (.error (gp sel),s) := by
  unfold Calculate_And_Check_Descriptor_Linear_Address
  spec_bind_with (liftM_run_of_ok ldt s)
  spec_bind_with (get_run s)
  spec_bind_with (invalid_ldt h)
  rfl

theorem outside_address (hw : UserState.Hardware inst i s)
    (global : Is_Local_Segment_Selector sel = .ok false)
    (outside : ¬ descriptorOffset sel + 8 ≤ 64) :
    (Calculate_And_Check_Descriptor_Linear_Address sel false false).run s =
      (.error (gp sel),s) := by
  obtain ⟨valid,hv⟩ := Option.isSome_iff_exists.mp hw.tables.ldtr
  have read : (Runtime.readInitialized s.LDTR.descriptor_valid : Walk.Action Bool).run s =
      (.ok valid,s) := by rw [hv]; rfl
  have add : Std.Bits.Add_int (n := 64) 0x1200000 (descriptorOffset sel) =
      .ok (gdtAddress sel) := by
    rw [stdAddInt_eq_ok _ _ (by decide), BitVec.ofInt_natCast]
    rfl
  have zero : Std.Bits.Add_int (n := 64) (gdtAddress sel) 0 = .ok (gdtAddress sel) := by
    rw [stdAddInt_eq_ok _ _ (by decide)]
    exact congrArg Except.ok (BitVec.add_zero _)
  unfold Calculate_And_Check_Descriptor_Linear_Address
  spec_bind_with (liftM_run_of_ok global s)
  spec_bind_with (get_run s)
  spec_bind_with read
  spec_bind_with (liftM_run_of_ok global s)
  spec_bind_with (get_run s)
  spec_bind_with (show (pure s.GDTR.base : Walk.Action Addr).run s = (.ok 0x1200000,s)
    from by rw [hw.tables.gdtr]; rfl)
  spec_bind_with (liftM_run_of_ok add s)
  spec_bind_with (liftM_run_of_ok zero s)
  spec_bind_with (zeroExtend_full_run s _)
  spec_bind_with (liftM_run_of_ok global s)
  spec_bind_with (get_run s)
  spec_bind_with (show (pure (Runtime.Unsigned s.GDTR.limit) : Walk.Action Int).run s =
    (.ok 63,s) from by rw [hw.tables.gdtr]; rfl)
  have bad : (descriptorOffset sel : Int) + 0 + 8 - 1 > 63 := by omega
  simp only [descriptorOffset,Runtime.Unsigned] at bad ⊢
  simp only [Bool.false_eq_true,↓reduceIte,bad,decide_true]
  rfl

def Allowed (sel : Segment_Selector) : Prop :=
  Is_Local_Segment_Selector sel = .ok false ∧ descriptorOffset sel + 8 ≤ 64

theorem rejected (hw : UserState.Hardware inst i s) (h : s.LDTR = mkNullSeg false)
    (seg : Segment) (nn : Is_Null_Segment_Selector sel = .ok false)
    (bad : ¬ Allowed sel) :
    (Load_Segment_Descriptor sel seg false).run s = (.error (gp sel),s) := by
  unfold Load_Segment_Descriptor
  spec_bind_with (liftM_run_of_ok nn s)
  rcases local_cases sel with ldt|global
  · exact specM_bind_run_error _ _ (local_address h ldt)
  · exact specM_bind_run_error _ _ (outside_address hw global (fun ok => bad ⟨global,ok⟩))

end Kernel.Proofs.Direct.UserInstr.Selector
