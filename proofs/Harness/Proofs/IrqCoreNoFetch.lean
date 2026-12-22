import Harness.Proofs.IrqCoreParts

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 16384
namespace JobChannel.HTTPS.Agent.Low.IrqAnchor
open X86Proofs X86 X86.Machine X86.Helpers X86.Runtime Kernel.Spec.Platform Kernel.Spec.Layout
open scoped X86.Machine.Hardware

def afterPoll [Bindings] (movss : Bool)
    (q : Except (Runtime.Error X86.Exception) Bool) : PartialSpecM X86.Exception ICpu Unit := do
  try
    let _ ← liftM q
    modify ({ · with Repeat_String_Operation := false })
    modify ({ · with Repeat_String_RF_Pending := false })
    modify ({ · with «MSRLIST::In_Process» := false })
  catch exception =>
    match exception with
    | .raised (.Exception_Taken _) =>
      Runtime.liftTotal (Event_Blocked.setMOVSS_BLOCKING false)
      modify ({ · with Repeat_String_Operation := false })
      modify ({ · with Repeat_String_RF_Pending := false })
      modify ({ · with «MSRLIST::In_Process» := false })
    | .raised (.Exception_Info e) =>
      Handle_Exception e.vector e.linear_address e.error_code
      Runtime.liftTotal (Event_Blocked.setMOVSS_BLOCKING false)
      modify ({ · with Repeat_String_Operation := false })
      modify ({ · with Repeat_String_RF_Pending := false })
      modify ({ · with «MSRLIST::In_Process» := false })
      if movss then
        Runtime.liftTotal Clear_Debug_Traps
    | .raised (.Instruction_Ended _) => pure ()
    | _ => throw exception
  Runtime.liftTotal __Trace_Next_Cycle

irq_anchor_actions afterPoll
irq_slice_actions afterPoll

theorem step_noFetch [Bindings] {s t : ICpu} {q : Except (Runtime.Error X86.Exception) Bool}
    (poll : Handle_Asynchronous_Event.run (resetStepFields s) = (q,t))
    (stops : q ≠ .ok false) :
    X86.Helpers.Step.run s = (afterPoll s.Event_Blocked.MOVSS_BLOCKING q).run t := by
  unfold X86.Helpers.Step afterPoll
  simp only [partialSpecM_get_bind_run, partialSpecM_modify_bind_run,
    partialSpecM_liftTotal_modify_bind_run, X86.Concurrent_Exception.setvalid,
    X86.Default_Error_Code.assign, x86_runtime, pure_bind]
  simp only [Bind.bind, ExceptT.bind, ExceptT.run, ExceptT.mk, StateT.bind, ExceptT.bindCont,
    tryCatch, tryCatchThe, MonadExceptOf.tryCatch, ExceptT.tryCatch, Runtime.liftTotal] at poll ⊢
  unfold resetStepFields at poll
  rw [poll]
  cases q with
  | ok v =>
    cases v
    · contradiction
    · rfl
  | error => rfl

end JobChannel.HTTPS.Agent.Low.IrqAnchor
