import Kernel.Proofs.BusRead
import X86Proofs.Step.Exception
import X86Proofs.Core.Flags

namespace Kernel.Proofs.Direct.UserFault
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

def Hardware (v : Int) : Prop :=
  v ∈ ([0,1,5,6,7,8,10,11,12,13,14,16,17,18,19,21] : List Int)

def savedFlags (s : BusCpu) (v : Int) : Addr :=
  if v == 1 then
    match s.Execution_Debug_Cause with
    | .Debug_General_Detect => BitVec.or s.RFLAGS 0x10000
    | .Debug_Trap => if s.Repeat_String_Operation then BitVec.or s.RFLAGS 0x10000 else s.RFLAGS
    | _ => s.RFLAGS
  else if v == 8 || v == 18 then s.RFLAGS else BitVec.or s.RFLAGS 0x10000

def withError (v : Int) : Bool :=
  v == DF_Exception || v == TS_Exception || v == NP_Exception || v == SS_Exception ||
    v == GP_Exception || v == PF_Exception || v == AC_Exception || v == CP_Exception

def clearedFlags (f : Addr) : Addr :=
  let f := Runtime.setSlice f 8 1 0
  let f := Runtime.setSlice f 9 1 0
  let f := Runtime.setSlice f 17 1 0
  let f := Runtime.setSlice f 16 1 0
  Runtime.setSlice f 14 1 0

variable {v : Int} {s : BusCpu}

theorem Hardware.range (h : Hardware v) : 0 ≤ v ∧ v < 32 ∧ v ≠ 2 := by
  simp only [Hardware,List.mem_cons,List.not_mem_nil,or_false] at h
  omega

def index (v : Int) (h : Hardware v) : Fin 32 :=
  ⟨v.toNat, by have := h.range; omega⟩

theorem index_val (h : Hardware v) : ((index v h).val : Int) = v :=
  Int.toNat_of_nonneg h.range.1

theorem Hardware.valid (h : Hardware v) : Runtime.inRange v 0 255 = true := by
  have := h.range
  simp only [Runtime.inRange,Bool.and_eq_true,decide_eq_true_eq]
  omega

theorem flag_save (h : Hardware v)
    (cause : v = 1 → s.Execution_Debug_Cause ≠ .Debug_No_Exception) :
    (Flags_To_Save_On_Exception .Hardware_Exception v).run s =
      (.ok (savedFlags s v),s) := by
  by_cases db : v = 1
  · subst v
    unfold Flags_To_Save_On_Exception
    spec_bind_rfl
    spec_bind_with (show (get : Runtime.SpecM X86.Exception BusCpu BusCpu).run s =
      (.ok s,s) from rfl)
    unfold savedFlags
    cases hc : s.Execution_Debug_Cause
    · exact (cause rfl hc).elim
    · rfl
    · spec_bind_with (show (get : Runtime.SpecM X86.Exception BusCpu BusCpu).run s =
        (.ok s,s) from rfl)
      cases s.Repeat_String_Operation <;> rfl
    · rfl
  · simp only [Hardware,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl <;> first | rfl | exact (db rfl).elim

theorem push_error (h : Hardware v) (mode : Current_Mode.run s = (.ok .IA32e_Mode,s)) :
    (Should_Push_Error_Code .Hardware_Exception v).run s = (.ok (withError v),s) :=
  shouldPushErrorCode_run_hardware s v h.valid mode

theorem masked (f : Addr) : (clearedFlags f).extractLsb' 9 1 = 0 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have : i = 0 := by omega
  subst i
  simp only [clearedFlags, BitVec.getLsbD_extractLsb']
  iterate 3 rw [getLsbD_setSlice_one _ _ _ _ (by decide)]
  rw [getLsbD_setSlice_one_self _ _ _ (by decide)]
  rfl

end Kernel.Proofs.Direct.UserFault
