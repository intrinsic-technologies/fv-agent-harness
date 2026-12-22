import Harness.Proofs.Guarantees.OnlineHistorySpec

set_option autoImplicit false

namespace Harness.Proofs.ServiceObservable.OnlineHistory

open Harness.Spec.Headline
open JobChannel (Bytes)
open JobChannel.HTTPS.Agent JobChannel.HTTPS.Agent.ServiceElf
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

def Read (r : KernelRun) (k n : Nat) (key : Bytes) (P : Nat → Slot.CPU → Prop) : Prop :=
  ∀ {i root s loop}, i < n → P i s → Code.Header root s (some key) loop →
    Code.Prefix .requestHead s [] →
    tlsAttempts r k n = tlsAttempts r k i ∨
      ∃ j u, ∃ q : Bytes, i < j ∧ j ≤ n ∧ P j u ∧
        Code.Body root u (some key) loop q.length ∧ Http.Cpu.At u 0x4a88 ∧
        Resident u.external (Code.Port.requestData.base u) q ∧ gpr u 13 = 1 ∧
        Pipes.taken r k j .request = Pipes.taken r k i .request ++
          (JobChannel.Harness.Frame.request q).bytes ∧
        tlsAttempts r k j = tlsAttempts r k i

def Gate (r : KernelRun) (k n : Nat) (key : Bytes) (P : Nat → Slot.CPU → Prop) : Prop :=
  ∀ {j root s loop} {q : Bytes}, j < n → P j s → Code.Supplies root →
    Code.Body root s (some key) loop q.length → Http.Cpu.At s 0x4a88 →
    Resident s.external (Code.Port.requestData.base s) q → gpr s 13 = 1 →
    tlsAttempts r k n = tlsAttempts r k j ∨
      ∃ m caller u,
        let checked := History.check loop.history q
        j < m ∧ m ≤ n ∧ P m u ∧
        Code.Posting root caller u (some key) (loop.booked checked.1 checked.2) checked.2 ∧
        checked.2 ≠ [] ∧ checked.2.length ≤ loop.remaining ∧
        Pipes.taken r k m .request = Pipes.taken r k j .request ∧
        tlsAttempts r k m = tlsAttempts r k j ++ [{tick := k+m, body := checked.2}]

end Harness.Proofs.ServiceObservable.OnlineHistory
