import Harness.Proofs.WriteCases
import Harness.Spec.Headline.Conversation
import Harness.Spec.Headline.Provider
import Harness.Proofs.ProcessResultsSpec

set_option autoImplicit false
set_option maxRecDepth 2048
set_option maxHeartbeats 350000
set_option backward.isDefEq.lazyWhnfCore true

namespace Harness.Proofs.ProcessDisclosure
open Harness.Spec.Headline
open JobChannel (Bytes)
open JobChannel.HTTPS.Agent JobChannel.HTTPS.Agent.ServiceElf

attribute [local irreducible] Harness.Spec.Runtime.Run.state Main.bootKey

variable {r : KernelRun} {k n : Nat}

open Harness.Proofs.WriteCases (classified classified_eq)

private theorem offline (boot : KernelRun → Nat → Option Bytes)
    (writes : classified boot r k n) (absent : boot r k = none) :
    tlsOut r k n = [] ∧ tlsAttempted r k n = [] ∧ tlsAccepted r k n = [] := by
  rw [classified,absent] at writes
  exact ⟨writes.1,writes.2.1,writes.2.2.1⟩

private theorem online (boot : KernelRun → Nat → Option Bytes) {token : Bytes}
    (writes : classified boot r k n) (present : boot r k = some token) :
    authorizedPosts r k token History.initial [] (tlsAttempts r k n) := by
  rw [classified,present] at writes
  exact writes.1

theorem missingKey (writes : AuthorizedWrites r k n) (noneAt : Main.bootKey r k = none) :
    tlsOut r k n = [] ∧ tlsAttempted r k n = [] ∧ tlsAccepted r k n = [] :=
  offline Main.bootKey (Eq.mp (congrFun (congrFun (congrFun classified_eq r) k) n) writes) noneAt

theorem withKey {token : Bytes} (writes : AuthorizedWrites r k n)
    (present : Main.bootKey r k = some token) :
    authorizedPosts r k token History.initial [] (tlsAttempts r k n) :=
  online Main.bootKey (Eq.mp (congrFun (congrFun (congrFun classified_eq r) k) n) writes) present

end Harness.Proofs.ProcessDisclosure
