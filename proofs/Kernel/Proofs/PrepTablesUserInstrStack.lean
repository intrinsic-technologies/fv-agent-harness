import Kernel.Proofs.PrepTablesUserInstrBounds
import X86Proofs.Step.Prefix

namespace Kernel.Proofs.Direct.UserInstr.Selector
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Statement DescriptorRead
open scoped X86.Machine.Hardware X86.Runtime.Syntax

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {seg : Segment} {sel : Segment_Selector} {s : BusCpu}

theorem values (nn : Is_Null_Segment_Selector sel = .ok false) (ok : Allowed sel) :
    value sel = 0x00af9b000000ffff ∨ value sel = 0x00cf93000000ffff ∨
    value sel = 0x00cf13000000ffff ∨ value sel = 0x00cff3000000ffff ∨
    value sel = 0x00affb000000ffff ∨ value sel = 0x01008b2020002068 ∨ value sel = 0 := by
  have pos := index_pos nn ok.1
  have within := ok.2
  rw [offset] at within
  let k := (Segment_Selector.Index sel).toNat
  have choices : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
  unfold value
  dsimp only [k] at choices
  rcases choices with hi|hi|hi|hi|hi|hi|hi <;> rw [hi] <;> decide

theorem stack_check (ss : seg.is_stack = some true)
    (nn : Is_Null_Segment_Selector sel = .ok false) (ok : Allowed sel) :
    Check_New_Stack_Segment (DescriptorRead.loaded seg sel (value sel)) 3 =
      if value sel = 0x00cff3000000ffff then .ok () else .error (gp sel) := by
  unfold Check_New_Stack_Segment
  simp only [DescriptorRead.loaded,ss,nn,Is_Data_Segment,Runtime.lift_no_source_exception_ok]
  rcases values nn ok with hi|hi|hi|hi|hi|hi|hi <;> rw [hi] <;>
    simp (config := {decide := true}) only [↓reduceIte] <;>
    rfl

def stackResult (seg : Segment) (sel : Segment_Selector) : Result Segment :=
  if Runtime.Unsigned (Segment_Selector.RPL sel) = 3 ∧ value sel = 0x00cff3000000ffff
  then .ok (DescriptorRead.loaded seg sel (value sel)) else .error (gp sel)

variable [inst : Bindings] {i : Fin 16}

theorem mode (hw : UserState.Hardware inst i s) :
    Current_Mode.run s = (.ok .IA32e_Mode,s) :=
  currentMode_run s (Walk.supported hw.machine.cr0).toProtectedModePaging hw.machine.lma

omit inst in
private theorem stack_tag (s : BusCpu) (ss : seg.is_stack = some true) :
    (Runtime.readInitialized seg.is_stack : Walk.Action Bool).run s = (.ok true,s) := by
  rw [ss]
  rfl

theorem stack_null (hw : UserState.Hardware inst i s)
    (ss : seg.is_stack = some true) (flags : Addr)
    (null : Is_Null_Segment_Selector sel = .ok true) :
    (Load_Stack_Segment sel seg 3 flags true).run s =
      (.error (.raised (.Exception_Info ⟨GP_Exception,0,0⟩)),s) := by
  have bad : ((Runtime.Unsigned (Segment_Selector.RPL sel) == 3) |||
      (Runtime.Unsigned (Segment_Selector.RPL sel) != 3)) = true := by
    exact (show ∀ x : BitVec 2, ((Runtime.Unsigned x == 3) |||
      (Runtime.Unsigned x != 3)) = true from by decide) _
  unfold Load_Stack_Segment
  spec_bind_rfl
  spec_bind_with (stack_tag s ss)
  spec_bind_rfl
  spec_bind_with (mode hw)
  spec_bind_with (liftM_run_of_ok null s)
  spec_bind_with (in64BitMode_of_flatCode64 hw.flat hw.machine.lma)
  spec_bind_with (liftM_run_of_ok (show Null_Segment seg = .ok (nullDataSegment seg) from rfl) s)
  simp only [bad,↓reduceIte]
  rfl

theorem stack_rejected (hw : UserState.Hardware inst i s)
    (ss : seg.is_stack = some true) (flags : Addr)
    (ldtr : s.LDTR = mkNullSeg false) (nn : Is_Null_Segment_Selector sel = .ok false)
    (bad : ¬ Allowed sel) :
    (Load_Stack_Segment sel seg 3 flags true).run s = (.error (gp sel),s) := by
  unfold Load_Stack_Segment
  spec_bind_rfl
  spec_bind_with (stack_tag s ss)
  spec_bind_rfl
  spec_bind_with (mode hw)
  spec_bind_with (liftM_run_of_ok nn s)
  exact specM_bind_run_error _ _ (rejected hw ldtr seg nn bad)

theorem stack_loaded (hw : UserState.Hardware inst i s)
    (gap : WordAt s.external.ram 0x1200018 0x00cf13000000ffff)
    (ss : seg.is_stack = some true) (flags : Addr)
    (nn : Is_Null_Segment_Selector sel = .ok false) (ok : Allowed sel) :
    (Load_Stack_Segment sel seg 3 flags true).run s = (stackResult seg sel,afterLinear s) := by
  unfold Load_Stack_Segment
  spec_bind_rfl
  spec_bind_with (stack_tag s ss)
  spec_bind_rfl
  spec_bind_with (mode hw)
  spec_bind_with (liftM_run_of_ok nn s)
  spec_bind_with (load hw gap sel seg nn ok.1 ok.2)
  have check := stack_check ss nn ok
  unfold stackResult
  simp only [show (DescriptorRead.loaded seg sel (value sel)).selector = sel from rfl,
    bne_iff_ne,ne_eq,nn,check]
  by_cases hr : Runtime.Unsigned (Segment_Selector.RPL sel) = 3
  · simp only [hr,not_true_eq_false,↓reduceIte,true_and]
    by_cases hv : value sel = 0x00cff3000000ffff
    · simp only [ite_eq_left hv]
      rw [hv]
      spec_bind_rfl
      spec_bind_rfl
      have ha : (Segment_Descriptor.A.partial (Runtime.InitializedBits.ofValue 0x00cff3000000ffff) :
          Walk.Action _).run (afterLinear s) = (.ok 1,afterLinear s) := rfl
      spec_bind_with ha
      rfl
    · simp only [hv,↓reduceIte]
      rfl
  · simp only [hr,not_false_eq_true,↓reduceIte,false_and]
    rfl

end Kernel.Proofs.Direct.UserInstr.Selector
