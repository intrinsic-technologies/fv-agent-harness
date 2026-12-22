import Kernel.Proofs.InterruptControlMode
import Kernel.Proofs.InterruptPush

namespace Kernel.Proofs.Direct.Nmi
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 750000

open Kernel.Spec.Guarantees.Definitions DescriptorRead InterruptPush

variable {s : BusCpu}

def image (s : BusCpu) : X86.State Ram := {s with external := s.external.ram}

def gateReads (s : BusCpu) : BusCpu :=
  dataAccess (afterLinear (afterLinear (afterLinear s))) "load"

def toStack (s : BusCpu) : BusCpu :=
  {s with
    Default_Error_Code := Runtime.setSlice s.Default_Error_Code 0 1 1
    oracle := oracleSkip s.oracle 1472
    traceEventsRev := List.replicate 4 ("isa.memory","load") ++ s.traceEventsRev}

theorem toStack_eq (s : BusCpu) :
    toStack s = {gateReads s with
      Default_Error_Code := Runtime.setSlice (gateReads s).Default_Error_Code 0 1 1} := by
  simp only [toStack,gateReads,dataAccess,afterLinear,oracleSkip_oracleSkip]
  rfl

def afterSave (s : BusCpu) : BusCpu :=
  {s with
    Default_Error_Code := 0
    external := InterruptFrame.pushed (image s) s.external
    oracle := oracleSkip s.oracle 3152
    traceEventsRev := List.replicate 5 ("isa.memory","store") ++
      List.replicate 4 ("isa.memory","load") ++ s.traceEventsRev}

theorem afterSave_eq (s : BusCpu) :
    afterSave s = {five (image s) (toStack s) with Default_Error_Code := 0} := by
  rw [five_eq]
  simp only [afterSave,toStack,oracleSkip_oracleSkip]
  rfl

def vectorEnd (s : BusCpu) : BusCpu :=
  {afterSave s with
    RIP := 0x207290
    Branch_Taken := true
    GPR := Vector.set (afterSave s).GPR (gprIndex 4) 0x1208fd8}

theorem save_flags (s : BusCpu) :
    (Flags_To_Save_On_Exception .Non_Maskable_Interrupt 2).run s =
      (.ok (expectedNmiSavedRflags (image s)),s) := by
  unfold Flags_To_Save_On_Exception
  spec_bind_rfl
  spec_bind_with (get_run s)
  unfold expectedNmiSavedRflags
  change _ = (Except.ok (ε := Runtime.Error X86.Exception) (if s.Repeat_String_Operation then BitVec.or s.RFLAGS RF_MASK else s.RFLAGS),s)
  cases eq : s.Repeat_String_Operation <;> rfl

theorem debug (s : BusCpu) (single : s.Debug_Single_Step_Trap_Detected = false)
    (task : s.Debug_Task_Switch_Trap_Detected = false) : Clear_Debug_Single_Step_Traps.run s =
      (.ok (),s) := by
  change (Except.ok (ε := Runtime.Error X86.Exception) (),
    {s with Debug_Single_Step_Trap_Detected := false, Debug_Task_Switch_Trap_Detected := false}) = _
  rw [← single]
  congr 2
  all_goals exact single.trans task.symm

theorem noVMX (h : s.VMX_Operation_Mode = .Outside_VMX_Operation) :
    (get : Walk.Action BusCpu).run s = (.ok {s with VMX_Operation_Mode := .Outside_VMX_Operation},s) := by
  rw [← h]; rfl

theorem runActive (a : s.Thread_Status = .THREAD_ACTIVE) :
    (get : Walk.Action BusCpu).run s = (.ok {s with Thread_Status := .THREAD_ACTIVE},s) := by
  rw [← a]; rfl

variable [inst : Bindings]

theorem no_error (hc : EntryCore inst s) :
    (Should_Push_Error_Code .Non_Maskable_Interrupt 2).run s = (.ok false,s) := by
  unfold Should_Push_Error_Code
  spec_run [Current_Mode => InterruptControl.mode hc]

theorem readControl (hc : EntryCore inst s) :
    (get : Walk.Action BusCpu).run s =
      (.ok {s with CPL := 0, IA32_EFER := {s.IA32_EFER with LMA := 1}},s) := by
  rw [← hc.priv,← hc.machine.lma]; rfl

theorem core_default (hc : EntryCore inst s) (v : Selector_Error_Code) :
    EntryCore inst {s with Default_Error_Code := v} := hc.transfer_eq rfl rfl

theorem gateCore (hc : EntryCore inst s) : EntryCore inst (gateReads s) :=
  InterruptFrame.after_load (core_afterLinear (core_afterLinear (core_afterLinear hc)))

theorem toStack_core (hc : EntryCore inst s) : EntryCore inst (toStack s) := by
  rw [toStack_eq]
  exact core_default (gateCore hc) _

theorem afterSave_core (hc : EntryCore inst s) : EntryCore inst (afterSave s) := by
  rw [afterSave_eq]
  exact core_default (five_core (toStack_core hc) (image s)) 0

omit inst in
theorem vectorEnd_eq (s : BusCpu) :
    vectorEnd s = {s with
      Default_Error_Code := 0
      RIP := 0x207290
      Branch_Taken := true
      GPR := Vector.set s.GPR (gprIndex 4) 0x1208fd8
      external := InterruptFrame.pushed (image s) s.external
      oracle := oracleSkip s.oracle 3152
      traceEventsRev := List.replicate 5 ("isa.memory","store") ++
        List.replicate 4 ("isa.memory","load") ++ s.traceEventsRev} := by
  rfl

end Kernel.Proofs.Direct.Nmi
