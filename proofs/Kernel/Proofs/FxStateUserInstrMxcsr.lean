import Kernel.Proofs.FxStateControl
import Kernel.Proofs.UserInstrPaths
import X86Proofs.Core.Float

namespace Kernel.Proofs.Direct.UserInstr.Fx
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
set_option backward.isDefEq.lazyWhnfCore false

def KeepsMX (s t : BusCpu) : Prop := FxState.ValidMXCSR s.MXCSR → FxState.ValidMXCSR t.MXCSR

def gp : Prefix.Error := .raised (.Exception_Info ⟨GP_Exception,0,0⟩)
def xm : Prefix.Error := .raised (.Exception_Info ⟨XM_Exception,0,0⟩)

theorem reserved (v : BitVec 32) (bad : ¬FxState.ValidMXCSR v) :
    Check_MXCSR_Reserved_Bits v = .error gp := by
  change MXCSR_Type.RESERVED v ≠ 0 at bad
  unfold Check_MXCSR_Reserved_Bits
  rw [stdIsZero_eq_ok _ (by decide),beq_eq_false_iff_ne.mpr bad]
  rfl

open Classical in
theorem load_run (s : BusCpu) (v : BitVec 32) :
    (Instructions.Operations.LDMXCSR v).run s =
      if FxState.ValidMXCSR v then (.ok (),{s with MXCSR := v}) else (.error gp,s) := by
  unfold Instructions.Operations.LDMXCSR
  dsimp only
  split
  · rename_i valid
    rw [FxState.check_mxcsr valid]
    rfl
  · rename_i bad
    rw [reserved v bad]
    rfl

theorem upper (v : BitVec 32) (f : BitVec 6) :
    (Runtime.setSlice v 0 6 f).extractLsb' 16 16 = v.extractLsb' 16 16 := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  rw [BitVec.getLsbD_extractLsb',BitVec.getLsbD_extractLsb',
    getLsbD_setSlice _ _ _ _ _ (by omega),ite_eq_right (by omega)]

def cleared (s : BusCpu) : BusCpu :=
  {s with
    Debug_Single_Step_Trap_Detected := false
    Debug_Task_Switch_Trap_Detected := false
    Debug_Breakpoint_Trap_Detected := false
    Debug_Bus_Lock_Trap_Detected := false
    Debug_Breakpoints_Matched := 0}

def prioritized (f mask : BitVec 6) : BitVec 6 := (FP.Prioritize_Exceptions f mask).toOption.getD 0

theorem prioritize_run (f mask : BitVec 6) :
    FP.Prioritize_Exceptions f mask = .ok (prioritized f mask) := by
  rfl

def flagged (s : BusCpu) (f mask : BitVec 6) : BusCpu :=
  {s with MXCSR := Runtime.setSlice s.MXCSR 0 6 (s.MXCSR.extractLsb' 0 6 ||| prioritized f mask)}

theorem flagged_keeps (s : BusCpu) (f mask : BitVec 6) : KeepsMX s (flagged s f mask) := by
  unfold KeepsMX flagged FxState.ValidMXCSR
  dsimp only
  rw [upper]
  exact id

theorem check_run (s : BusCpu) (cr : s.CR4 = 0x620) (f mask : BitVec 6) :
    (FP.Check_Exceptions f mask).run s =
      if f &&& ~~~mask = 0 then (.ok (),flagged s f mask)
      else (.error xm,cleared (flagged s f mask)) := by
  have clear : Clear_Debug_Traps.run (flagged s f mask) =
      (.ok (),cleared (flagged s f mask)) := rfl
  have os : (X86.CR4.OSXMMEXCPT : Runtime.SpecM X86.Exception BusCpu _).run
      (cleared (flagged s f mask)) = (.ok 1#1,cleared (flagged s f mask)) := by
    change (Except.ok (s.CR4.extractLsb' 10 1),_) = _
    rw [cr]
    rfl
  unfold FP.Check_Exceptions
  refine (specM_bind_run _ _ (mxcsrFlags_run s)).trans ?_
  refine (specM_bind_run _ _ (liftM_run_of_ok (prioritize_run f mask) s)).trans ?_
  refine (specM_bind_run _ _ (mxcsrSetFlags_run s _)).trans ?_
  refine (specM_bind_run _ _ (liftM_run_of_ok (stdIsZero_eq_ok (n := 6) _ (by decide)) _)).trans ?_
  by_cases h : f &&& ~~~mask = 0
  · simp only [h,beq_self_eq_true,Bool.not_true,Bool.false_eq_true,↓reduceIte]
    rfl
  · simp only [beq_eq_false_iff_ne.mpr h,Bool.not_false,h,↓reduceIte]
    refine (specM_bind_run _ _ clear).trans ?_
    exact (specM_bind_run _ _ os).trans rfl

end Kernel.Proofs.Direct.UserInstr.Fx
