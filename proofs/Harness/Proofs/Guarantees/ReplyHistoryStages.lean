import Harness.Proofs.Guarantees.ReplyHistoryLocated

set_option autoImplicit false
namespace Harness.Proofs.ReplyHistory

open Harness.Spec.Headline
open JobChannel (Bytes)
open JobChannel.Harness (Frame)
open JobChannel.HTTPS.Agent JobChannel.HTTPS.Agent.ServiceElf
open Http.Cpu (PositiveReads)

abbrev Headers := Nat → History.State → Prop

def Boot (r : KernelRun) (k n : Nat) (P : Headers) : Prop :=
  Pipes.sent r k n .reply = [] ∨
  ∃ i, i ≤ n ∧ P i History.initial ∧ Pipes.sent r k i .reply = [] ∧
    Pipes.taken r k i .request = [] ∧ tlsAttempts r k i = []

structure Tried (r : KernelRun) (k i j : Nat) (h : History.State)
    (q : Bytes) (x : TlsExchange) : Prop where
  admitted : (History.check h q).2 ≠ []
  body : x.body = (History.check h q).2
  request : Pipes.taken r k j .request = Pipes.taken r k i .request ++ (Frame.request q).bytes
  attempts : tlsAttempts r k j = tlsAttempts r k i ++ [x]

def Observation (check : RoomCheck) (r : KernelRun) (k n i : Nat) (h : History.State)
    (q : Bytes) (x : TlsExchange) (accept : Bool) : Prop :=
  Reached (History.check h q).1 (Http.response x.reads.reverse) →
    check r k n (Pipes.sent r k i .reply) x (Decode.fn (Http.response x.reads.reverse)).2.length accept

def ErrorCause (check : RoomCheck) (r : KernelRun) (k n i : Nat) (h : History.State)
    (q : Bytes) (x : TlsExchange) : Prop :=
  (∃ reason, readClockRejected r k n (Pipes.sent r k i .reply) reason) ∨
  Http.response x.reads.reverse = [] ∨
  ((History.reply Decode.fn (History.check h q).1 (Http.response x.reads.reverse)).2 = [] ∧
    Observation check r k n i h q x false)

inductive Turn (check : RoomCheck) (r : KernelRun) (k n : Nat)
    (P : Headers) (i : Nat) (h : History.State) : Prop where
  | pending (before : tlsAttempts r k i <+: tlsAttempts r k n)
      (silent : Pipes.sent r k n .reply = Pipes.sent r k i .reply)
  | unavailable {out : Bytes} (same : tlsAttempts r k n = tlsAttempts r k i)
      (sent : Pipes.sent r k n .reply = Pipes.sent r k i .reply ++ out)
      (piece : out <+: [0x12,0,0,0,0])
  | error {j q x out} (tried : Tried r k i j h q x) (bound : j ≤ n)
      (last : tlsAttempts r k n = tlsAttempts r k j)
      (valid : PositiveReads x.reads.reverse) (cause : ErrorCause check r k n i h q x)
      (sent : Pipes.sent r k n .reply = Pipes.sent r k i .reply ++ out)
      (piece : out <+: [0x12,0,0,0,0])
  | writing {j q x next body out} (tried : Tried r k i j h q x) (bound : j ≤ n)
      (last : tlsAttempts r k n = tlsAttempts r k j)
      (reply : Accepted r k n (Pipes.sent r k i .reply) h q x.reads.reverse next body)
      (test : Observation check r k n i h q x true)
      (sent : Pipes.sent r k n .reply = Pipes.sent r k i .reply ++ out)
      (piece : out <+: (Frame.reply body).bytes)
  | complete {j q x next body} (tried : Tried r k i j h q x) (later : i < j) (bound : j ≤ n)
      (reply : Accepted r k n (Pipes.sent r k i .reply) h q x.reads.reverse next body)
      (test : Observation check r k n i h q x true)
      (sent : Pipes.sent r k j .reply = Pipes.sent r k i .reply ++ (Frame.reply body).bytes)
      (header : P j next)

def Stages (check : RoomCheck) : Prop :=
  ∀ (r : KernelRun) (ed : JobChannel.Controller.Edition), PinnedRun r ed →
    ∀ k n, Kernel.Spec.Guarantees.FirstUser r.state k →
      r.Covered (k+n) → TlsLibraryContractAt r (k+n) → ∃ P, Boot r k n P ∧
        ∀ {i h}, i < n → P i h → Turn check r k n P i h

def Composition (check : RoomCheck) : Prop := Stages check → LocatedHistories check

end Harness.Proofs.ReplyHistory
