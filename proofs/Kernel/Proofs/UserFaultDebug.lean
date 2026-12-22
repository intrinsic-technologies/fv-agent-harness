import Kernel.Proofs.Translate
import X86Proofs.Step.Debug

namespace Kernel.Proofs.Direct.UserFault
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option pp.structureInstances false

def debugEnabled (s : BusCpu) : Bool :=
  not s.Event_Blocked.MOVSS_BLOCKING and not
    (s.AET_EVENT_CTRL.ENABLE == 1 and s.AET_EVENT_CTRL.DATA_BREAKPOINT == 1)

def debugPending (s : BusCpu) : Bool :=
  s.Debug_Single_Step_Trap_Detected or s.Debug_Task_Switch_Trap_Detected or
    s.Debug_Breakpoint_Trap_Detected or s.Debug_Bus_Lock_Trap_Detected

def debugSuccess (s : BusCpu) (branch : Bool) : BusCpu :=
  {s with Debug_Single_Step_Trap_Detected :=
    if s.RFLAGS.extractLsb' 8 1 == 1 and (s.IA32_DEBUGCTL.extractLsb' 1 1 == 0 or branch)
    then true else s.Debug_Single_Step_Trap_Detected}

private def setBS (s : BusCpu) : BusCpu :=
  {s with DR6 := if s.Debug_Single_Step_Trap_Detected then
    Runtime.setSlice s.DR6 14 1 1 else s.DR6}

private def setBT (s : BusCpu) : BusCpu :=
  {s with DR6 := if s.Debug_Task_Switch_Trap_Detected then
    Runtime.setSlice s.DR6 15 1 1 else s.DR6}

private def setBLD (s : BusCpu) : BusCpu :=
  {s with DR6 := if s.Debug_Bus_Lock_Trap_Detected then
    Runtime.setSlice s.DR6 11 1 0 else s.DR6}

def debugCleared (s : BusCpu) : BusCpu :=
  {s with
    DR6 := Runtime.setSlice (setBLD (setBT (setBS s))).DR6 0 4 (s.Debug_Breakpoints_Matched or 0)
    IA32_DEBUGCTL := Runtime.setSlice s.IA32_DEBUGCTL 1 1 0
    Debug_Single_Step_Trap_Detected := false
    Debug_Task_Switch_Trap_Detected := false
    Debug_Breakpoint_Trap_Detected := false
    Debug_Bus_Lock_Trap_Detected := false
    Debug_Breakpoints_Matched := 0}

def debugFault (s : BusCpu) : BusCpu :=
  {debugCleared s with Execution_Debug_Cause := .Debug_Trap}

def debugInfo : Exception_Info := ⟨1,0,0⟩
def debugGap : String := "unimplemented feature: DR Match Trigger Inputs"

variable {s : BusCpu}

private theorem stepBS (s : BusCpu) (k : Walk.Action Unit) :
    (if s.Debug_Single_Step_Trap_Detected then (DR6.setBS 1 >>= fun _ => k) else k).run s =
      k.run (setBS s) := by
  unfold setBS
  split <;> rfl

private theorem stepBT (s : BusCpu) (k : Walk.Action Unit) :
    (if s.Debug_Task_Switch_Trap_Detected then (DR6.setBT 1 >>= fun _ => k) else k).run s =
      k.run (setBT s) := by
  unfold setBT
  split <;> rfl

private theorem stepBLD (s : BusCpu) (k : Walk.Action Unit) :
    (if s.Debug_Bus_Lock_Trap_Detected then (DR6.setBLD 0 >>= fun _ => k) else k).run s =
      k.run (setBLD s) := by
  unfold setBLD
  split <;> rfl

private theorem arm (s : BusCpu) (branch : Bool) :
    (do if (← RFLAGS.TF) == 1 and ((← IA32_DEBUGCTL.BTF) == 0 or branch) then
          modify ({· with Debug_Single_Step_Trap_Detected := true}) : Walk.Action Unit).run s =
      (.ok (),debugSuccess s branch) := by
  spec_bind_with (show RFLAGS.TF.run s = (.ok (s.RFLAGS.extractLsb' 8 1),s) from rfl)
  spec_bind_with (show IA32_DEBUGCTL.BTF.run s = (.ok (s.IA32_DEBUGCTL.extractLsb' 1 1),s) from rfl)
  unfold debugSuccess
  split <;> rfl

private theorem either_run {test : Prop} [Decidable test] {l r : Walk.Action Unit}
    {out : Except (Runtime.Error X86.Exception) Unit × BusCpu}
    (yes : l.run s = out) (no : r.run s = out) :
    (if test then l else r).run s = out := by
  split <;> assumption

variable [inst : Bindings]

private theorem runDebug (flat : FlatCode64 s.CS) (lma : s.IA32_EFER.LMA = 1)
    (dr : s.DR7 = 0x400) (branch pttt : Bool)
    (feature : Prelude.ReportsCPUFeature inst.processor s CPUID_PTTT_Encoding pttt) :
    (Check_Debug_Traps branch).run s =
      if debugEnabled s && debugPending s then
        if pttt then (.error (.externalFailure debugGap),debugCleared s)
        else (.error (.raised (.Exception_Info debugInfo)),debugFault s)
      else (.ok (),debugSuccess s branch) := by
  have hg : (get : Walk.Action BusCpu).run s = (.ok s,s) := rfl
  have hr : RFLAGS.RF.run s = (.ok (s.RFLAGS.extractLsb' 16 1),s) := rfl
  have hf : CPUID_PTTT.run (debugCleared s) = (.ok pttt,debugCleared s) :=
    readCPUIDFeature_run (reportsCPUFeature_of_sameControls
      (show SameControls s (debugCleared s) from ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩)
      feature)
  unfold Check_Debug_Traps
  rw [accelerated_eq_self]
  unfold Check_Debug_Traps.source
  iterate 5 spec_bind_with hg
  cases hen : debugEnabled s
  · unfold debugEnabled at hen
    simp only [hen,Bool.false_eq_true,↓reduceIte,Bool.false_and]
    exact arm s branch
  · unfold debugEnabled at hen
    simp only [hen,↓reduceIte,Bool.true_and]
    spec_bind_with hg
    spec_bind_with hr
    apply either_run
    case' yes => spec_bind_with (getInstructionBreakpointMatch_run s flat lma ⟨dr⟩)
    case' no =>
      spec_bind_with (show (Std.Bits.Zero 4 : Walk.Action (BitVec 4)).run s = (.ok 0,s) from rfl)
      spec_bind_rfl!
    all_goals
      iterate 4 spec_bind_with hg
      cases hpend : debugPending s
      · unfold debugPending at hpend
        simp only [hpend,Bool.false_eq_true,↓reduceIte]
        exact arm s branch
      · unfold debugPending at hpend
        simp only [hpend,↓reduceIte]
        spec_bind_with hg
        refine Eq.trans (stepBS s _) ?_
        spec_bind_rfl
        refine Eq.trans (stepBT (setBS s) _) ?_
        spec_bind_rfl
        refine Eq.trans (stepBLD (setBT (setBS s)) _) ?_
        spec_bind_rfl
        spec_bind_rfl
        spec_bind_rfl!
        spec_bind_rfl
        spec_bind_with hf
        cases pttt <;> rfl

theorem debug_cases (env : Walk.PlatformControls inst) (flat : FlatCode64 s.CS)
    (lma : s.IA32_EFER.LMA = 1) (dr : s.DR7 = 0x400) (branch : Bool) :
    (∀ bus es, (Check_Debug_Traps branch).run {s with external := bus, traceEventsRev := es} =
      (.ok (),debugSuccess {s with external := bus, traceEventsRev := es} branch)) ∨
    (∀ bus es, (Check_Debug_Traps branch).run {s with external := bus, traceEventsRev := es} =
      (.error (.raised (.Exception_Info debugInfo)),
        debugFault {s with external := bus, traceEventsRev := es})) ∨
    (∀ bus es, (Check_Debug_Traps branch).run {s with external := bus, traceEventsRev := es} =
      (.error (.externalFailure debugGap),debugCleared {s with external := bus, traceEventsRev := es})) := by
  obtain ⟨pttt,feat⟩ := env.features s CPUID_PTTT_Encoding
  have hr (bus : Uart.Bus) (es : List (String × String)) :=
    runDebug (s := {s with external := bus, traceEventsRev := es}) flat lma dr branch pttt
      (reportsCPUFeature_of_sameControls
        (show SameControls s {s with external := bus, traceEventsRev := es} from
          ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩) feat)
  cases h : debugEnabled s && debugPending s
  · left
    intro bus es
    refine (hr bus es).trans ?_
    exact ite_eq_right (show ¬(debugEnabled s && debugPending s) = true by simp only [h]; decide)
  · cases pttt with
    | false =>
      right; left
      intro bus es
      refine (hr bus es).trans ?_
      exact ite_eq_left h
    | true =>
      right; right
      intro bus es
      refine (hr bus es).trans ?_
      exact ite_eq_left h

end Kernel.Proofs.Direct.UserFault
