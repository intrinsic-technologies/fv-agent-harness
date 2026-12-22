import Harness.Proofs.Guarantees.OnlineHistoryPhysicalSpec
import Harness.Proofs.HighMainWriteJournalSpec

set_option autoImplicit false

namespace Harness.Proofs.ServiceObservable.OnlineHistory

open Harness.Spec.Headline
open JobChannel (Bytes)
open JobChannel.HTTPS.Agent JobChannel.HTTPS.Agent.ServiceElf
open JobChannel.HTTPS.Agent.ServiceElf.Transport
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

def JournalGate (r : KernelRun) (k n : Nat) : Prop :=
  ∀ {j root s loop} {q : Bytes}, j < n → HttpRoute.Ready r k n j s → Code.Supplies root →
    Code.Body root s (Main.bootKey r k) loop q.length → Http.Cpu.At s 0x4a88 →
    Resident s.external (Code.Port.requestData.base s) q → gpr s 13 = 1 →
    (tlsAttempts r k n = tlsAttempts r k j ∧ HighMain.WritePrefix r k j n Code.Failure.bytes) ∨
      ∃ m caller u,
        let checked := History.check loop.history q
        j < m ∧ m ≤ n ∧ HttpRoute.Ready r k n m u ∧
        Code.Posting root caller u (Main.bootKey r k) (loop.booked checked.1 checked.2) checked.2 ∧
        checked.2 ≠ [] ∧ checked.2.length ≤ loop.remaining ∧
        Pipes.taken r k m .request = Pipes.taken r k j .request ∧
        tlsAttempts r k m = tlsAttempts r k j ++ [{tick := k+m, body := checked.2}] ∧
        Pipes.sent r k m .reply = Pipes.sent r k j .reply

def GateAtCuts : Prop :=
  ∀ {r : KernelRun} {k n : Nat}, HighMain.Run r k (k+n) → JournalGate r k n

def PhysicalReply : Prop :=
  ∀ {r : KernelRun} {k n : Nat} {key : Bytes},
    HighMain.Run r k (k+n) → Main.bootKey r k = some key →
      Reply r k n key (HttpRoute.Ready r k n)

end Harness.Proofs.ServiceObservable.OnlineHistory
