import Kernel.Proofs.PrepNmiPush
import Kernel.Proofs.PrepNmiGate
import Kernel.Proofs.PrepNmiEffects

namespace Kernel.Proofs.Direct.PrepNmi
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware Kernel.Proofs.Direct.PrepRam
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 750000

open Kernel.Spec.Guarantees.Definitions
open DescriptorRead (kss)

variable {s : Cpu}

def gateReads (early : Bool) (s : Cpu) : Cpu :=
  let t := afterLinear (afterLinear (afterLinear s))
  if early then t else dataAccess t "load"

def toStack (early : Bool) (s : Cpu) : Cpu :=
  {s with
    Default_Error_Code := Runtime.setSlice s.Default_Error_Code 0 1 1
    oracle := oracleSkip s.oracle (if early then 1008 else 1472)
    traceEventsRev := List.replicate (loads early) ("isa.memory","load") ++ s.traceEventsRev}

theorem toStack_eq (early : Bool) (s : Cpu) :
    toStack early s = {gateReads early s with
      Default_Error_Code := Runtime.setSlice (gateReads early s).Default_Error_Code 0 1 1} := by
  cases early <;> simp only [toStack,gateReads,loads,dataAccess,afterLinear,
    Bool.false_eq_true,↓reduceIte,oracleSkip_oracleSkip] <;> rfl

def afterSave (early : Bool) (s : Cpu) : Cpu :=
  {s with
    Default_Error_Code := 0
    external := pushed early s s.external
    oracle := oracleSkip s.oracle (deliveryBits early)
    traceEventsRev := List.replicate 5 ("isa.memory","store") ++
      List.replicate (loads early) ("isa.memory","load") ++ s.traceEventsRev}

theorem afterSave_eq (early : Bool) (s : Cpu) :
    afterSave early s = {five early s (toStack early s) with Default_Error_Code := 0} := by
  rw [five_eq]
  cases early <;> simp only [afterSave,toStack,deliveryBits,
    Bool.false_eq_true,↓reduceIte,oracleSkip_oracleSkip] <;> rfl

def vectorEnd (early : Bool) (s : Cpu) : Cpu :=
  {clearResumeFlag (afterSave early s) with
    RIP := 0x207290
    Branch_Taken := true
    GPR := Vector.set s.GPR (gprIndex 4) (slot early 0)}

theorem save_flags (s : Cpu) :
    (Flags_To_Save_On_Exception .Non_Maskable_Interrupt 2).run s =
      (.ok (expectedNmiSavedRflags s),s) := by
  unfold Flags_To_Save_On_Exception
  spec_bind_rfl
  spec_bind_with (get_run s)
  unfold expectedNmiSavedRflags
  change _ = (Except.ok (ε := Runtime.Error X86.Exception) (if s.Repeat_String_Operation then BitVec.or s.RFLAGS RF_MASK else s.RFLAGS),s)
  cases eq : s.Repeat_String_Operation <;> rfl

theorem debug (s : Cpu) (single : s.Debug_Single_Step_Trap_Detected = false)
    (task : s.Debug_Task_Switch_Trap_Detected = false) : Clear_Debug_Single_Step_Traps.run s =
      (.ok (),s) := by
  change (Except.ok (ε := Runtime.Error X86.Exception) (),
    {s with Debug_Single_Step_Trap_Detected := false, Debug_Task_Switch_Trap_Detected := false}) = _
  rw [← single]
  congr 2
  all_goals exact single.trans task.symm

theorem noVMX (h : s.VMX_Operation_Mode = .Outside_VMX_Operation) :
    (get : Action Cpu).run s = (.ok {s with VMX_Operation_Mode := .Outside_VMX_Operation},s) := by
  rw [← h]; rfl

theorem runActive (a : s.Thread_Status = .THREAD_ACTIVE) :
    (get : Action Cpu).run s = (.ok {s with Thread_Status := .THREAD_ACTIVE},s) := by
  rw [← a]; rfl

variable [inst : Bindings]

theorem no_error (hc : PrepRam.Core inst s) :
    (Should_Push_Error_Code .Non_Maskable_Interrupt 2).run s = (.ok false,s) := by
  unfold Should_Push_Error_Code
  spec_run [Current_Mode => mode hc]

theorem readControl (hc : PrepRam.Core inst s) :
    (get : Action Cpu).run s =
      (.ok {s with CPL := 0, IA32_EFER := {s.IA32_EFER with LMA := 1}},s) := by
  rw [← hc.priv,← hc.machine.lma]; rfl

theorem core_default (hc : PrepRam.Core inst s) (v : Selector_Error_Code) :
    PrepRam.Core inst {s with Default_Error_Code := v} := hc.transfer_eq rfl rfl

theorem gateCore (early : Bool) (hc : PrepRam.Core inst s) : PrepRam.Core inst (gateReads early s) := by
  have h := core_afterLinear (core_afterLinear (core_afterLinear hc))
  cases early
  · exact core_afterLoad h
  · exact h

theorem toStack_core (early : Bool) (hc : PrepRam.Core inst s) : PrepRam.Core inst (toStack early s) := by
  rw [toStack_eq]
  exact core_default (gateCore early hc) _

theorem five_core (early : Bool) (hc : PrepRam.Core inst s) (b : Cpu) :
    PrepRam.Core inst (five early b s) := by
  apply hc.transfer (five_fixed early b s)
  rw [five_external]
  exact pages early b s.external

theorem afterSave_core (early : Bool) (hc : PrepRam.Core inst s) : PrepRam.Core inst (afterSave early s) := by
  rw [afterSave_eq]
  exact core_default (five_core early (toStack_core early hc) s) 0

theorem core_clean (hc : PrepRam.Core inst s) : PrepRam.Core inst (clearResumeFlag s) :=
  hc.flagsRepeat _ s.Repeat_String_Operation

omit inst in
theorem vectorEnd_eq (early : Bool) (s : Cpu) :
    vectorEnd early s = {s with
      Default_Error_Code := 0
      RIP := 0x207290
      RFLAGS := clean s.RFLAGS
      Branch_Taken := true
      GPR := Vector.set s.GPR (gprIndex 4) (slot early 0)
      external := pushed early s s.external
      oracle := oracleSkip s.oracle (deliveryBits early)
      traceEventsRev := List.replicate 5 ("isa.memory","store") ++
        List.replicate (loads early) ("isa.memory","load") ++ s.traceEventsRev} := by
  rfl

end Kernel.Proofs.Direct.PrepNmi
