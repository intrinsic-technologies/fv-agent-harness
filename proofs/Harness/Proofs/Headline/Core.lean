import Harness.Spec.Headline.Conversation
import Harness.Proofs.PipeTransferJournal

set_option autoImplicit false
namespace Harness.Proofs.Headline

open Harness.Spec.Headline
open JobChannel (Bytes fits requestMax)
open JobChannel.Harness JobChannel.HTTPS JobChannel.HTTPS.Agent
open JobChannel.Controller (Edition owner)

private theorem skipCommands (cs : List Call) (out : List Output) :
    expected .request (written cs ++ out) = expected .request out := by
  induction cs with
  | nil => rfl
  | cons c cs ih => exact ih

private theorem addRequest (q : Bytes) (remaining : Nat) (fs : List Frame)
    (ok : affordable remaining q)
    (h : (stream fs).length ≤ remaining - requestCost q) :
    (stream (Frame.request q :: fs)).length ≤ remaining := by
  have len : (Frame.request q).bytes.length = requestCost q := by
    rw [Frame.bytes, List.length_append]
    rfl
  change ((Frame.request q).bytes ++ stream fs).length ≤ _
  rw [List.length_append, len]
  have room := ok.2
  omega

private theorem requestLimits {cfg : Config} {fuel : Nat} {hist : List JobChannel.Harness.Record}
    {net results : Bytes} {out : List Output} (h : Authorized cfg fuel hist net results out) :
    (stream (expected .request out)).length ≤ fuel := by
  induction h with
  | silent => exact Nat.zero_le _
  | last room => exact addRequest _ _ [] room (Nat.zero_le _)
  | @interrupted fuel history items rest results issued room _ _ _ =>
    have noRequest : expected .request (written issued) = [] := by
      rw [← List.append_nil (written issued), skipCommands]
      rfl
    apply addRequest _ fuel (expected .request (written issued)) room
    rw [noRequest]
    exact Nat.zero_le _
  | @round fuel history records rest tail out room _ _ _ _ _ ih =>
    apply addRequest _ fuel (expected .request
      (written (commands (records.map JobChannel.Harness.Record.item)) ++ out)) room
    rw [skipCommands]
    exact ih

theorem coreRequests {r : KernelRun} {k n : Nat} {ed : Edition}
    (frames : Pipes.Frames r k n) (emits : Core.Emits r k n (owner ed)) :
    CoreRequests r k n ed := by
  let replies := Pipes.sent r k n .reply
  let results := Pipes.sent r k n .result
  have limits := requestLimits (core_guarantees (owner ed) replies results).1
  exact ⟨(frames.account .request).2.1, emits.requests, Nat.le_trans emits.requests.length_le limits⟩

theorem coreRequests_zero (r : KernelRun) (k : Nat) (ed : Edition) :
    CoreRequests r k 0 ed :=
  ⟨List.nil_prefix, List.nil_prefix, Nat.zero_le _⟩

end Harness.Proofs.Headline
