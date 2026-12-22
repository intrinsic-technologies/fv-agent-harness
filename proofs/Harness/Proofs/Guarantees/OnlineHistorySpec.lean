import Harness.Proofs.Guarantees.AuthorizePath
import Harness.Proofs.Guarantees.HttpRouteSpec

set_option autoImplicit false

namespace Harness.Proofs.ServiceObservable.OnlineHistory

open Harness.Spec.Headline
open JobChannel (Bytes)
open JobChannel.Harness (Frame)
open JobChannel.HTTPS.Agent JobChannel.HTTPS.Agent.ServiceElf
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

def Boot (r : KernelRun) (k n : Nat) (key : Bytes) (P : Nat → Slot.CPU → Prop) : Prop :=
  tlsAttempts r k n = [] ∨
    ∃ i root s began, i ≤ n ∧ P i s ∧
      Code.Supplies root ∧ Decode.Loaded root.external ∧
      Code.Header root s (some key) (Main.start began) ∧ Code.Prefix .requestHead s [] ∧
      Pipes.taken r k i .request = [] ∧ tlsAttempts r k i = []

def Header (r : KernelRun) (k n : Nat) (key : Bytes) (P : Nat → Slot.CPU → Prop) : Prop :=
  ∀ {i : Nat} {root s : Slot.CPU} {loop : Main.Loop}, i < n → P i s → Code.Supplies root → Decode.Loaded root.external →
    Code.Header root s (some key) loop → Code.Prefix .requestHead s [] →
    tlsAttempts r k n = tlsAttempts r k i ∨
      ∃ m caller u q,
        let checked := History.check loop.history q
        i < m ∧ m ≤ n ∧ P m u ∧
        Code.Posting root caller u (some key) (loop.booked checked.1 checked.2) checked.2 ∧
        checked.2 ≠ [] ∧ checked.2.length ≤ loop.remaining ∧
        Pipes.taken r k m .request = Pipes.taken r k i .request ++ (Frame.request q).bytes ∧
        tlsAttempts r k m = tlsAttempts r k i ++ [{tick := k+m, body := checked.2}]

def Reply (r : KernelRun) (k n : Nat) (key : Bytes) (P : Nat → Slot.CPU → Prop) : Prop :=
  ∀ {l : Nat} {root s : Slot.CPU} {loop : Main.Loop} {raw : Bytes}, l < n → P l s → Code.Supplies root → Decode.Loaded root.external →
    Code.Response root s (some key) loop raw → raw ≠ [] →
    tlsAttempts r k n = tlsAttempts r k l ∨
      ∃ j u,
        let result := History.reply Decode.fn loop.history raw
        l < j ∧ j ≤ n ∧ P j u ∧ result.2 ≠ [] ∧
        Code.Header root u (some key) {loop with history := result.1} ∧
        Code.Prefix .requestHead u [] ∧ Pipes.taken r k j .request = Pipes.taken r k l .request ∧
        tlsAttempts r k j = tlsAttempts r k l

def Stages : Prop :=
  ∀ (r : KernelRun) (ed : JobChannel.Controller.Edition), PinnedRun r ed →
    ∀ k n, Kernel.Spec.Guarantees.FirstUser r.state k → r.Covered (k+n) →
      TlsLibraryContractAt r (k+n) → ∀ key, Main.bootKey r k = some key →
        ∃ P, Boot r k n key P ∧ Header r k n key P ∧
          HttpRoute.Post r k n key P ∧ Reply r k n key P

def Composition : Prop := Stages → KeyedPath

end Harness.Proofs.ServiceObservable.OnlineHistory
