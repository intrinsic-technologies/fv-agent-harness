import Harness.Proofs.Guarantees.ReplyHistory

set_option autoImplicit false
namespace Harness.Proofs.ReplyHistory

open Harness.Spec.Headline
open JobChannel (Bytes fits replyMax)
open JobChannel.Harness (Frame readItems commands)
open JobChannel.HTTPS.Agent JobChannel.HTTPS.Agent.ServiceElf
open Http.Cpu (PositiveReads)

abbrev RoomCheck :=
  KernelRun → Nat → Nat → Bytes → TlsExchange → Nat → Bool → Prop

def Reached (h : History.State) (raw : Bytes) : Prop :=
  h.mode = .awaiting ∧ fits (4 * replyMax) raw.length ∧
  fits replyMax (Decode.fn raw).1.length ∧
  ∃ items fresh, readItems (Decode.fn raw).1 = some items ∧
    History.inspect items h.seen = some fresh ∧ (commands items).isEmpty = false ∧
    (Decode.fn raw).2 ≠ []

def Measured (check : RoomCheck) (r : KernelRun) (k n turn : Nat) (prior : Bytes)
    (h : History.State) (q : Bytes) (bs : List Bytes) (accept : Bool) : Prop :=
  ∃ x, (tlsAttempts r k n)[turn]? = some x ∧ x.reads.reverse = bs ∧
    x.body = (History.check h q).2 ∧
    (Reached (History.check h q).1 (Http.response bs) →
      check r k n prior x (Decode.fn (Http.response bs)).2.length accept)

def Rejection (check : RoomCheck) (r : KernelRun) (k n turn : Nat) (prior : Bytes)
    (h : History.State) (q : Bytes) (bs : List Bytes) : Prop :=
  (∃ reason, readClockRejected r k n prior reason) ∨
  Http.response bs = [] ∨
  ((History.reply Decode.fn (History.check h q).1 (Http.response bs)).2 = [] ∧
    Measured check r k n turn prior h q bs false)

inductive Located (check : RoomCheck) (r : KernelRun) (k n : Nat) :
    Nat → Bytes → History.State → Bytes → List (List Bytes) → Bytes → Prop where
  | pending {turn prior h requests groups} :
      Located check r k n turn prior h requests groups []
  | unavailable {turn prior h requests out}
      (sent : out <+: [0x12,0,0,0,0]) :
      Located check r k n turn prior h requests [] out
  | error {turn prior h q requests bs out}
      (admitted : (History.check h q).2 ≠ []) (valid : PositiveReads bs)
      (cause : Rejection check r k n turn prior h q bs) (sent : out <+: [0x12,0,0,0,0]) :
      Located check r k n turn prior h ((Frame.request q).bytes ++ requests) [bs] out
  | writing {turn prior h q requests bs next body out}
      (reply : Accepted r k n prior h q bs next body)
      (test : Measured check r k n turn prior h q bs true)
      (sent : out <+: (Frame.reply body).bytes) :
      Located check r k n turn prior h ((Frame.request q).bytes ++ requests) [bs] out
  | complete {turn prior h q requests bs groups next body out}
      (reply : Accepted r k n prior h q bs next body)
      (test : Measured check r k n turn prior h q bs true)
      (later : Located check r k n (turn+1) (prior ++ (Frame.reply body).bytes)
        next requests groups out) :
      Located check r k n turn prior h ((Frame.request q).bytes ++ requests) (bs :: groups)
        ((Frame.reply body).bytes ++ out)

def LocatedAt (check : RoomCheck) (r : KernelRun) (k n : Nat) : Prop :=
  Located check r k n 0 [] History.initial (Pipes.taken r k n .request)
    (ServiceObservable.readGroups (tlsAttempts r k n)) (Pipes.sent r k n .reply)

def LocatedHistories (check : RoomCheck) : Prop :=
  ∀ (r : KernelRun) (ed : JobChannel.Controller.Edition), PinnedRun r ed →
    ∀ t, r.Covered t → TlsLibraryContractAt r t →
      LocatedAt check r (userStart r t) (t - userStart r t)

end Harness.Proofs.ReplyHistory
