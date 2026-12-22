import Kernel.Proofs.Boundary

namespace Kernel.Proofs.Direct.UserRun
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.Checked.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

structure Deferred [Bindings] (s : BusCpu) : Prop where
  event : Handle_Asynchronous_Event.run (resetStepFields s) = (.ok false,resetStepFields s)
  active : s.Thread_Status = .THREAD_ACTIVE
  cr4 : Prelude.CR4.VirtualInterruptsDisabled s.CR4

def decoderInput (d : BusCpu) : BusCpu :=
  {clearResumeFlag d with Repeat_String_RF_Pending := false}

def clearShadow (t : BusCpu) : BusCpu :=
  {t with Event_Blocked := { t.Event_Blocked with MOVSS_BLOCKING := false }}

def normalExit (s t : BusCpu) : BusCpu :=
  finishStep (if s.Event_Blocked.MOVSS_BLOCKING then clearShadow t else t)

def faultExit (s t : BusCpu) : BusCpu :=
  if s.Event_Blocked.MOVSS_BLOCKING then
    {finishFault t with
      Debug_Single_Step_Trap_Detected := false, Debug_Task_Switch_Trap_Detected := false,
      Debug_Breakpoint_Trap_Detected := false, Debug_Bus_Lock_Trap_Detected := false,
      Debug_Breakpoints_Matched := 0}
  else finishFault t

variable [Bindings] {s d t u : BusCpu}

omit [Bindings] in
private theorem clearRF (s : BusCpu) :
    (X86.RFLAGS.setRF 0).run s = (.ok (),clearResumeFlag s) := rfl

local macro "open_step" : tactic => `(tactic| (
  unfold X86.Helpers.Step
  simp only [partialSpecM_get_bind_run, partialSpecM_modify_bind_run,
    partialSpecM_liftTotal_modify_bind_run, X86.Concurrent_Exception.setvalid,
    X86.Default_Error_Code.assign, x86_runtime, pure_bind]))

local macro "to_debug" s:term:max h:term:max : tactic => `(tactic| (
  refine (partialSpecM_liftTotal_bind_run _ _ ($h).event).trans ?_
  simp only [Bool.not_false, ↓reduceIte, partialSpecM_get_bind_run]
  simp only [show (resetStepFields $s).Thread_Status = .THREAD_ACTIVE from ($h).active]
  refine (partialSpecM_liftTotal_bind_run _ _ (inPVIMode_run (resetStepFields $s) ($h).cr4)).trans ?_
  refine (partialSpecM_liftTotal_bind_run _ _ (inVMEMode_run (resetStepFields $s) ($h).cr4)).trans ?_
  have hvif : X86.RFLAGS.VIF.run (resetStepFields $s) =
      (.ok (BitVec.extractLsb' 19 1 ($s).RFLAGS), resetStepFields $s) := rfl
  have hvip : X86.RFLAGS.VIP.run (resetStepFields $s) =
      (.ok (BitVec.extractLsb' 20 1 ($s).RFLAGS), resetStepFields $s) := rfl
  refine (partialSpecM_liftTotal_bind_run _ _ hvif).trans ?_
  refine (partialSpecM_liftTotal_bind_run _ _ hvip).trans ?_
  simp only [HOr.hOr, OrOp.or, strictOr, HAnd.hAnd, AndOp.and, strictAnd,
    Bool.false_or, Bool.false_and, Bool.false_eq_true, ↓reduceIte]))

local macro "to_fetch" s:term:max h:term:max hd:term:max : tactic => `(tactic| (
  to_debug $s $h
  refine (partialSpecM_liftTotal_bind_run _ _ $hd).trans ?_
  refine (partialSpecM_liftTotal_bind_run _ _ (clearRF _)).trans ?_
  simp only [partialSpecM_modify_bind_run]))

theorem step_normal (h : Deferred s)
    (debug : (Check_Debug_Traps s.Branch_Taken).run (resetStepFields s) = (.ok (),d))
    (fetch : Fetch_And_Execute.run (decoderInput d) = some (.ok (),t))
    (mode : In64BitMode t) :
    X86.Machine.step s = some (.next (normalExit s t)) := by
  have result : X86.Helpers.Step.run s = some (.ok (),normalExit s t) := by
    open_step
    refine (partialSpecM_bind_run _ _ (t := normalExit s t) (value := ()) ?_).trans ?_
    · apply partialSpecM_tryCatch_run
      to_fetch s h debug
      refine (partialSpecM_bind_run _ _ fetch).trans ?_
      have check : In64BitMode {t with RIP := t.Next_IP} := mode.of_cs_lma_eq rfl rfl
      have check' : In64BitMode {clearShadow t with RIP := t.Next_IP} := mode.of_cs_lma_eq rfl rfl
      cases shadow : s.Event_Blocked.MOVSS_BLOCKING <;>
        simp only [shadow, normalExit, Bool.false_eq_true, ↓reduceIte,
          X86.Event_Blocked.setMOVSS_BLOCKING, partialSpecM_liftTotal_modify_bind_run,
          partialSpecM_get_bind_run]
      all_goals
        by_cases advance : (!t.Branch_Taken && !t.Repeat_String_Operation &&
            !t.«MSRLIST::In_Process») = true
        · simp only [advance, ↓reduceIte, finishStep, X86.RIP.assign, clearShadow]
          first
          | refine (partialSpecM_liftTotal_bind_run _ _ check).trans ?_
          | refine (partialSpecM_liftTotal_bind_run _ _ check').trans ?_
          rfl
        · simp only [advance, Bool.false_eq_true, ↓reduceIte, finishStep, clearShadow]
          rfl
    · rfl
  unfold X86.Machine.step
  rw [result]
  rfl

theorem step_external (h : Deferred s)
    (debug : (Check_Debug_Traps s.Branch_Taken).run (resetStepFields s) = (.ok (),d))
    {msg : String}
    (fetch : Fetch_And_Execute.run (decoderInput d) = some (.error (.externalFailure msg),t)) :
    X86.Machine.step s = some (.failed (.externalFailure msg) t) := by
  have result : X86.Helpers.Step.run s = some (.error (.externalFailure msg),t) := by
    open_step
    apply partialSpecM_bind_run_error
    rw [partialSpecM_tryCatch_run_error _ _ (e := .externalFailure msg) (t := t) ?body]
    · rfl
    case body =>
      to_fetch s h debug
      exact partialSpecM_bind_run_error _ _ fetch
  unfold X86.Machine.step
  rw [result]
  rfl

theorem step_fault (h : Deferred s)
    (debug : (Check_Debug_Traps s.Branch_Taken).run (resetStepFields s) = (.ok (),d))
    {info : Exception_Info}
    (fetch : Fetch_And_Execute.run (decoderInput d) =
      some (.error (.raised (.Exception_Info info)),t))
    (handle : (Handle_Exception info.vector info.linear_address info.error_code).run t =
      some (.ok (),u)) :
    X86.Machine.step s = some (.next (faultExit s u)) := by
  have result : X86.Helpers.Step.run s = some (.ok (),faultExit s u) := by
    open_step
    refine (partialSpecM_bind_run _ _ (t := faultExit s u) (value := ()) ?_).trans ?_
    · rw [partialSpecM_tryCatch_run_error _ _ (e := .raised (.Exception_Info info)) (t := t) ?body]
      · rw [partialSpecM_bind_run _ _ handle]
        cases shadow : s.Event_Blocked.MOVSS_BLOCKING <;> simp only [faultExit, shadow] <;> rfl
      case body =>
        to_fetch s h debug
        exact partialSpecM_bind_run_error _ _ fetch
    · rfl
  unfold X86.Machine.step
  rw [result]
  rfl

theorem step_debug_fault (h : Deferred s) {info : Exception_Info}
    (debug : (Check_Debug_Traps s.Branch_Taken).run (resetStepFields s) =
      (.error (.raised (.Exception_Info info)),t))
    (handle : (Handle_Exception info.vector info.linear_address info.error_code).run t =
      some (.ok (),u)) :
    X86.Machine.step s = some (.next (faultExit s u)) := by
  have result : X86.Helpers.Step.run s = some (.ok (),faultExit s u) := by
    open_step
    refine (partialSpecM_bind_run _ _ (t := faultExit s u) (value := ()) ?_).trans ?_
    · rw [partialSpecM_tryCatch_run_error _ _ (e := .raised (.Exception_Info info)) (t := t) ?body]
      · rw [partialSpecM_bind_run _ _ handle]
        cases shadow : s.Event_Blocked.MOVSS_BLOCKING <;> simp only [faultExit, shadow] <;> rfl
      case body =>
        to_debug s h
        apply partialSpecM_bind_run_error
        exact congrArg some debug
    · rfl
  unfold X86.Machine.step
  rw [result]
  rfl

theorem step_debug_external (h : Deferred s) {msg : String}
    (debug : (Check_Debug_Traps s.Branch_Taken).run (resetStepFields s) =
      (.error (.externalFailure msg),t)) :
    X86.Machine.step s = some (.failed (.externalFailure msg) t) := by
  have result : X86.Helpers.Step.run s = some (.error (.externalFailure msg),t) := by
    open_step
    apply partialSpecM_bind_run_error
    rw [partialSpecM_tryCatch_run_error _ _ (e := .externalFailure msg) (t := t) ?body]
    · rfl
    case body =>
      to_debug s h
      apply partialSpecM_bind_run_error
      exact congrArg some debug
  unfold X86.Machine.step
  rw [result]
  rfl

omit [Bindings] in
theorem raw_gap {e : PlatformEnv} {a : PlatformState} {msg : String}
    (ring : a.cpu.CPL = 3) (rpl : a.cpu.CS.selector.extractLsb' 0 2 = 3#2)
    (tag : msg.startsWith "unimplemented feature: " = true)
    (step : letI : Bindings := bindAt e a
            X86.Machine.step (input e a) = some (.failed (.externalFailure msg) t)) :
    UserGap e a :=
  (userGap_iff_raw e a).mpr ⟨ring,rpl,msg,t,step,tag⟩

end Kernel.Proofs.Direct.UserRun
