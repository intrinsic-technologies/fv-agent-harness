import Kernel.Proofs.PrepTablesUserInstrStack
import Kernel.Proofs.UserInstrFull

namespace Kernel.Proofs.Direct.UserInstr.Selector
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Statement DescriptorRead
open scoped X86.Machine.Hardware X86.Runtime.Syntax

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {seg : Segment} {sel : Segment_Selector} {s : BusCpu} {is64 : Bool}

def userDescriptor (v : Addr) : Prop := v = 0x00cff3000000ffff ∨ v = 0x00affb000000ffff

instance (v : Addr) : Decidable (userDescriptor v) := by unfold userDescriptor; infer_instance

def dataResult (seg : Segment) (sel : Segment_Selector) : Result Segment :=
  if userDescriptor (value sel) then .ok (DescriptorRead.loaded seg sel (value sel)) else .error (gp sel)

private theorem readTag {b : Option Bool} (s : BusCpu) (h : b = some false) :
    (Runtime.readInitialized b : Walk.Action Bool).run s = (.ok false,s) := by rw [h]; rfl

theorem rpl_le (sel : Segment_Selector) :
    decide (Runtime.Unsigned (Segment_Selector.RPL sel) > 3) = false := by
  have h : (Segment_Selector.RPL sel).toNat < 4 := (Segment_Selector.RPL sel).isLt
  exact decide_eq_false (by unfold Runtime.Unsigned; omega)

theorem user_get (hc : s.CPL = 3) : (get : Walk.Action BusCpu).run s =
    (.ok {s with CPL := 3},s) := by rw [← hc]; rfl

variable [inst : Bindings] {i : Fin 16}

theorem data_null (hw : UserState.Hardware inst i s)
    (role : Role seg is64) (flags : Addr)
    (null : Is_Null_Segment_Selector sel = .ok true) :
    (Load_Data_Segment sel seg flags false).run s =
      (.ok {nullDataSegment seg with selector := sel},s) := by
  unfold Load_Data_Segment
  spec_bind_with (readTag s role.stack)
  spec_bind_with (readTag s role.code)
  spec_bind_rfl
  spec_bind_with (mode hw)
  spec_bind_with (liftM_run_of_ok null s)
  rfl

theorem data_rejected (hw : UserState.Hardware inst i s)
    (role : Role seg is64) (flags : Addr)
    (ldtr : s.LDTR = mkNullSeg false) (nn : Is_Null_Segment_Selector sel = .ok false)
    (bad : ¬ Allowed sel) :
    (Load_Data_Segment sel seg flags false).run s = (.error (gp sel),s) := by
  unfold Load_Data_Segment
  spec_bind_with (readTag s role.stack)
  spec_bind_with (readTag s role.code)
  spec_bind_rfl
  spec_bind_with (mode hw)
  spec_bind_with (liftM_run_of_ok nn s)
  exact specM_bind_run_error _ _ (rejected hw ldtr seg nn bad)

theorem data_loaded (hw : UserState.Hardware inst i s)
    (gap : WordAt s.external.ram 0x1200018 0x00cf13000000ffff)
    (role : Role seg is64) (flags : Addr)
    (nn : Is_Null_Segment_Selector sel = .ok false) (ok : Allowed sel) :
    (Load_Data_Segment sel seg flags false).run s = (dataResult seg sel,afterLinear s) := by
  unfold Load_Data_Segment
  spec_bind_with (readTag s role.stack)
  spec_bind_with (readTag s role.code)
  spec_bind_rfl
  spec_bind_with (mode hw)
  spec_bind_with (liftM_run_of_ok nn s)
  spec_bind_with (load hw gap sel seg nn ok.1 ok.2)
  spec_bind_with (liftM_run_of_ok (code sel) (afterLinear s))
  unfold dataResult
  simp only [DescriptorRead.loaded,Is_Non_Conforming_Code_Segment,Is_Data_Segment,
    Is_Code_Segment,userDescriptor]
  rcases values nn ok with hi|hi|hi|hi|hi|hi|hi <;> rw [hi]
  all_goals
    spec_run_until [MonadState.get => user_get hw.afterLinear.cpl,
      Segment_Descriptor.R.partial => rfl,Segment_Descriptor.DPL.partial => rfl]
  all_goals
    have rights : ∀ r d : Runtime.Bits 2,
        (decide (Runtime.Unsigned r > Runtime.Unsigned d) ||| decide (3 > Runtime.Unsigned d)) =
          decide (3 > Runtime.Unsigned d) := by decide
    erw [rights]
    rfl

end Kernel.Proofs.Direct.UserInstr.Selector
