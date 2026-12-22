import Harness.Proofs.ServiceObservableJournal

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000
set_option backward.isDefEq.lazyWhnfCore true

namespace Harness.Proofs.ServiceObservable
open Harness.Spec.Headline Harness.Spec.ServiceSlot Harness.Spec.ServiceSecurity
open Kernel.Spec.Machine Kernel.Spec.Guarantees JobChannel.HTTPS.Agent JobChannel.HTTPS.Agent.ServiceElf
open JobChannel (Bytes)

attribute [local irreducible] Harness.Spec.Runtime.Run.state Main.bootKey

variable {r : KernelRun} {k n : Nat}

theorem online_bytes {key : Bytes}
    (auth : authorizedPosts r k key History.initial [] (tlsAttempts r k n)) :
    let stream := (tlsAttempts r k n).flatMap fun x => Http.header key x.body.length ++ x.body
    tlsAccepted r k n <+: stream ∧
    ∀ p ∈ tlsAttempted r k n, p.2 <+: stream.drop p.1 := by
  obtain ⟨accepted,fit⟩ := posts_stream auth
  refine ⟨accepted,?_⟩
  rw [attempted_eq]
  intro p mem
  obtain ⟨before,w,after,whereAt,rfl⟩ := record_member mem
  simp only [Nat.zero_add]
  exact fit before w after whereAt

end Harness.Proofs.ServiceObservable
