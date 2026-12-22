import Harness.Proofs.Guarantees.OnlineHistoryJournalSpec

set_option autoImplicit false

namespace Harness.Proofs.ServiceObservable.OnlineHistory

open Harness.Spec.Headline
open Harness.Proofs.Headline.Transport (Socket)
open JobChannel (Bytes)
open JobChannel.HTTPS.Agent JobChannel.HTTPS.Agent.ServiceElf
open JobChannel.HTTPS.Agent.ServiceElf.Transport
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

def AdmissionClock : Prop :=
  ∀ {r : KernelRun} {k n i : Nat} {z : Socket} {s x a : Slot.CPU},
    HighMain.Run r k (k+n) →
    JournalLinked (k+i) r k i (k+n) (AppWalk.config r k) z a →
    CertClockCall s x a 0x4a95 →
    (JournalQuiet r (k+i) (k+n) ∧ PostCalls r (k+i) (k+n)) ∨
      ∃ j b value, i < j ∧ JournalLinked (k+i) r k j (k+n) (AppWalk.config r k) z b ∧
        (physicalEnv r k (k+n)).syscall a b ∧ Clock.Response a b value

def PostArrival : Prop :=
  ∀ {r : KernelRun} {k n i : Nat} {z : Socket} {root caller s u : Slot.CPU}
      {loop : Main.Loop} {wire : Bytes},
    HighMain.Run r k (k+n) →
    JournalLinked (k+i) r k i (k+n) (AppWalk.config r k) z s →
    JournalTarget s.RIP → CertWalk s u →
    Code.Posting root caller u (Main.bootKey r k) loop wire →
    (JournalQuiet r (k+i) (k+n) ∧ PostCalls r (k+i) (k+n)) ∨
      ∃ m, i < m ∧ JournalLinked (k+m) r k m (k+n) (AppWalk.config r k) z u ∧
        PostCalls r (k+i) (k+m) ∧
        tlsAttempts r k m = tlsAttempts r k i ++ [{tick := k+m, body := wire}]

end Harness.Proofs.ServiceObservable.OnlineHistory
