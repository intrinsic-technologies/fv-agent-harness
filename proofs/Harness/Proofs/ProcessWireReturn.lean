import Harness.Proofs.ProcessWire
import Harness.Proofs.SpecSupport.Platform.Publication

namespace Harness.Proofs.ProcessWire
open Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open Harness.Spec.Runtime JobChannel.HTTPS.Agent
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 8192
variable {r : KernelRun} {n j k : Nat}

theorem offline_after_post (kernel : JobChannel.HTTPS.Agent.Kernel)
    (kicked : Tx.txDoorbellWrites (r.obs j) ≠ []) (lt : j < n)
    (offline : Tx.nicOffline KernelLinkMap.pinned (r.state n))
    (total : Tx.publishedCount r.obs n = Tx.publishedCount r.obs j + 1)
    (le : n ≤ k) (covered : r.Covered (k+1)) :
    Tx.nicOffline KernelLinkMap.pinned (r.state k) ∧
    Tx.publishedCount r.obs k = Tx.publishedCount r.obs j + 1 ∧
    Tx.txDoorbellWrites (r.obs k) = [] := by
  obtain ⟨p,i,g,_,quarantine⟩ :=
    (kernel.step r j (covered.mono (by omega))).authority.1 kicked
  have freeze : ∀ t, n ≤ t → r.Covered (t+1) →
      Tx.nicOffline KernelLinkMap.pinned (r.state t) →
      Tx.publishedCount r.obs t = Tx.publishedCount r.obs j + 1 →
      Tx.nicOffline KernelLinkMap.pinned (r.state (t+1)) ∧ Tx.txDoorbellWrites (r.obs t) = [] := by
    intro t bound cov off same
    have kept := quarantine t (Nat.le_trans (Nat.le_of_lt lt) bound) cov same off
    exact ⟨kept.1,kept.2.1⟩
  induction le with
  | refl => exact ⟨offline,total,(freeze n (Nat.le_refl _) covered offline total).2⟩
  | @step t le ih =>
    have prior := covered.mono (Nat.le_succ (t+1))
    obtain ⟨off,same,gone⟩ := ih prior
    have next := (freeze t le prior off same).1
    have eq : Tx.publishedCount r.obs (t+1) = Tx.publishedCount r.obs j + 1 := by
      rw [pubSucc,same,gone,List.length_nil,Nat.add_zero]
    exact ⟨next,eq,(freeze (t+1) (Nat.le.step le) covered next eq).2⟩

end Harness.Proofs.ProcessWire
