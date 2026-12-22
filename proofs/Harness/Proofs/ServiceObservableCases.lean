import Harness.Proofs.WriteCases
import Harness.Proofs.ServiceObservableAuthorized

set_option autoImplicit false
set_option maxHeartbeats 350000
set_option maxRecDepth 2048
set_option backward.isDefEq.lazyWhnfCore true

namespace Harness.Proofs.ServiceObservable

open Harness.Spec.Headline Harness.Spec.ServiceSlot Harness.Spec.ServiceSecurity
open Kernel.Spec.Machine Kernel.Spec.Guarantees JobChannel.HTTPS.Agent JobChannel.HTTPS.Agent.ServiceElf
open JobChannel (Bytes)

attribute [local irreducible] Harness.Spec.Runtime.Run.state Main.bootKey

variable {r : KernelRun} {k n : Nat}

open Harness.Proofs.WriteCases (classified classified_eq)

private theorem offline (boot : KernelRun → Nat → Option Bytes) (absent : boot r k = none)
    (silent : ∀ i < n, serviceArrival r (k+i) SecureForeign.mbedtls_ssl_write.pc = false)
    (noTx : ∀ i < n, Transport.entered Harness.Spec.Runtime.large r.state (k+i) 0 →
      gpr (r.state (k+i)).cpu 0 ≠ 34) : classified boot r k n := by
  obtain ⟨out,attempted,accepted⟩ := no_plaintext silent
  rw [classified,absent]
  exact ⟨out,attempted,accepted,noTx⟩

private theorem online (boot : KernelRun → Nat → Option Bytes) {key : Bytes} (present : boot r k = some key)
    (auth : authorizedPosts r k key History.initial [] (tlsAttempts r k n))
    (size : ((tlsAttempts r k n).map fun x => x.body.length).sum ≤ JobChannel.HTTPS.allowance) :
    classified boot r k n := by
  obtain ⟨accepted,attempted⟩ := online_bytes auth
  rw [classified,present]
  exact ⟨auth,size,accepted,attempted⟩

theorem offline_authorized (absent : Main.bootKey r k = none)
    (silent : ∀ i < n, serviceArrival r (k+i) SecureForeign.mbedtls_ssl_write.pc = false)
    (noTx : ∀ i < n, Transport.entered Harness.Spec.Runtime.large r.state (k+i) 0 →
      gpr (r.state (k+i)).cpu 0 ≠ 34) : AuthorizedWrites r k n := by
  exact Eq.mpr (congrFun (congrFun (congrFun classified_eq r) k) n)
    (offline Main.bootKey absent silent noTx)

theorem online_authorized {key : Bytes} (present : Main.bootKey r k = some key)
    (auth : authorizedPosts r k key History.initial [] (tlsAttempts r k n))
    (size : ((tlsAttempts r k n).map fun x => x.body.length).sum ≤ JobChannel.HTTPS.allowance) :
    AuthorizedWrites r k n := by
  exact Eq.mpr (congrFun (congrFun (congrFun classified_eq r) k) n)
    (online Main.bootKey present auth size)

end Harness.Proofs.ServiceObservable
