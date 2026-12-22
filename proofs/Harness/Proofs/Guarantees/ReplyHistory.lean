import Harness.Proofs.ServiceObservableCompare
import Harness.Proofs.ServiceDecode
import Harness.Spec.Headline.Run

set_option autoImplicit false
namespace Harness.Proofs.ReplyHistory

open Harness.Spec.Headline
open JobChannel (Bytes)
open JobChannel.Harness (Frame)
open JobChannel.HTTPS.Agent JobChannel.HTTPS.Agent.ServiceElf
open Http.Cpu (PositiveReads AllBlocksUsed)

structure Accepted (r : KernelRun) (k n : Nat) (prior : Bytes) (h : History.State)
    (q : Bytes) (bs : List Bytes) (next : History.State) (body : Bytes) : Prop where
  admitted : (History.check h q).2 ≠ []
  valid : PositiveReads bs
  used : AllBlocksUsed bs
  parsed : Http.response bs ≠ []
  converted : History.reply Decode.fn (History.check h q).1 (Http.response bs) = (next, body)
  frame : (Frame.reply body).ok .reply
  passed : readClockPassed r k n prior

def Refused (r : KernelRun) (k n : Nat) (prior : Bytes) (h : History.State)
    (q : Bytes) (bs : List Bytes) : Prop :=
  (∃ reason, readClockRejected r k n prior reason) ∨
  Http.response bs = [] ∨
  (History.reply Decode.fn (History.check h q).1 (Http.response bs)).2 = []

inductive Ordered (r : KernelRun) (k n : Nat) :
    Bytes → History.State → Bytes → List (List Bytes) → Bytes → Prop where
  | pending {prior h requests groups} :
      Ordered r k n prior h requests groups []
  | unavailable {prior h requests out}
      (sent : out <+: [0x12,0,0,0,0]) :
      Ordered r k n prior h requests [] out
  | error {prior h q requests bs out}
      (admitted : (History.check h q).2 ≠ []) (valid : PositiveReads bs)
      (cause : Refused r k n prior h q bs) (sent : out <+: [0x12,0,0,0,0]) :
      Ordered r k n prior h ((Frame.request q).bytes ++ requests) [bs] out
  | writing {prior h q requests bs next body out}
      (reply : Accepted r k n prior h q bs next body)
      (sent : out <+: (Frame.reply body).bytes) :
      Ordered r k n prior h ((Frame.request q).bytes ++ requests) [bs] out
  | complete {prior h q requests bs groups next body out}
      (reply : Accepted r k n prior h q bs next body)
      (later : Ordered r k n (prior ++ (Frame.reply body).bytes) next requests groups out) :
      Ordered r k n prior h ((Frame.request q).bytes ++ requests) (bs :: groups)
        ((Frame.reply body).bytes ++ out)

def AtCut (r : KernelRun) (k n : Nat) : Prop :=
  Ordered r k n [] History.initial (Pipes.taken r k n .request)
    (ServiceObservable.readGroups (tlsAttempts r k n)) (Pipes.sent r k n .reply)

def Histories : Prop :=
  ∀ (r : KernelRun) (ed : JobChannel.Controller.Edition), PinnedRun r ed →
    ∀ t, r.Covered t → TlsLibraryContractAt r t →
      AtCut r (userStart r t) (t - userStart r t)

end Harness.Proofs.ReplyHistory
