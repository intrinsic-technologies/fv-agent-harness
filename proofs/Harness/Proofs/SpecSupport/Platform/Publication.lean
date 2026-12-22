import Harness.Spec.Platform.Route
import Harness.Proofs.FamilyChoice

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
namespace JobChannel.HTTPS.Agent
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World Kernel.Spec.Layout
open Harness.Spec.Runtime Kernel.Spec.Guarantees.Definitions Kernel.Spec.Guarantees
variable {r : KernelRun} {j j' n n' p q id id' k : Nat} {f g : ByteArray}

theorem pubSucc (r : KernelRun) (k : Nat) :
    Tx.publishedCount r.obs (k+1) = Tx.publishedCount r.obs k + (Tx.txDoorbellWrites (r.obs k)).length := by
  simp [Tx.publishedCount,prefixEventCount,prefixEvents,List.range_succ]

theorem sentSucc (r : KernelRun) (k : Nat) :
    Tx.emittedCount r.obs (k+1) = Tx.emittedCount r.obs k + (r.obs k).txFrames.length := by
  simp [Tx.emittedCount,prefixEventCount,prefixEvents,List.range_succ]

theorem pubLe (r : KernelRun) (le : j ≤ k) :
    Tx.publishedCount r.obs j ≤ Tx.publishedCount r.obs k := by
  induction le with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [pubSucc]; omega

theorem sentLe (r : KernelRun) (le : j ≤ k) :
    Tx.emittedCount r.obs j ≤ Tx.emittedCount r.obs k := by
  induction le with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [sentSucc]; omega

theorem Sent.ordinal (a : Sent r n j id f) : Tx.emittedCount r.obs n = Tx.publishedCount r.obs j :=
  a.publish.2.2.2.1

theorem Sent.next (a : Sent r n j id f) :
    Tx.publishedCount r.obs (j+1) = Tx.emittedCount r.obs n + 1 := by
  rw [pubSucc,a.publish.2.2.2.2.1,← a.ordinal]
  rfl

theorem Sent.before (a : Sent r n j id f) (lt : n < k) :
    Tx.emittedCount r.obs n < Tx.emittedCount r.obs k := by
  have bound := sentLe r (show n+1 ≤ k from lt)
  rw [sentSucc,a.packet,List.length_singleton] at bound
  exact bound

theorem Sent.order (a : Sent r n j id f) (b : Sent r n' j' id' g) (lt : n < n') :
    j < j' := by
  have bound := a.before lt
  rw [a.ordinal,b.ordinal] at bound
  exact Nat.lt_of_not_ge fun le => Nat.not_lt_of_le (pubLe r le) bound

theorem Sent.same (a : Sent r n j id f) (b : Sent r n j' id' g) :
    j = j' ∧ id = id' ∧ f = g := by
  have co : j = j' := by
    rcases Nat.lt_trichotomy j j' with lt | eq | gt
    · have h := pubLe r (show j+1 ≤ j' from lt)
      rw [a.next,← b.ordinal] at h
      omega
    · exact eq
    · have h := pubLe r (show j'+1 ≤ j from gt)
      rw [b.next,← a.ordinal] at h
      omega
  subst j'
  have ia := a.publish.2.2.2.2.2.2.2.2.1
  have ib := b.publish.2.2.2.2.2.2.2.2.1
  refine ⟨rfl,?_,by simpa only [List.cons.injEq,and_true] using a.packet.symm.trans b.packet⟩
  rw [ia] at ib
  omega

theorem Kernel.singleUse (kernel : Kernel) (covered : r.Covered (n+1))
    (out : (r.obs n).txFrames ≠ []) :
    ∃ j id f, Sent r n j id f ∧
      (∀ j' i g, Sent r n j' i g → j = j' ∧ id = i ∧ f = g) ∧
      ∀ t i g, Sent r t j i g → t = n := by
  obtain ⟨j,i,f,a⟩ := (kernel.step r n covered).sent out
  refine ⟨j,i,f,a,fun _ _ _ b => a.same b,?_⟩
  intro t _ _ b
  rcases Nat.lt_trichotomy t n with lt | eq | gt
  · exact False.elim (Nat.lt_irrefl _ (b.order a lt))
  · exact eq
  · exact False.elim (Nat.lt_irrefl _ (a.order b gt))

theorem Kernel.limit (kernel : Kernel) (r : KernelRun) (k : Nat) (covered : r.Covered k) :
    Tx.emittedCount r.obs k ≤ Tx.publishedCount r.obs k := by
  induction k with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
    rw [sentSucc]
    by_cases idle : (r.obs k).txFrames = []
    · rw [idle,List.length_nil,Nat.add_zero]
      exact Nat.le_trans (ih (covered.mono (Nat.le_succ _))) (pubLe r (Nat.le_succ _))
    · obtain ⟨j,id,f,h⟩ := (kernel.step r k covered).sent idle
      rw [h.packet,List.length_singleton,← h.next]
      exact pubLe r (Nat.succ_le_succ h.atOrBefore)

theorem Sent.sealed (a : Sent r n j id f) (kernel : Kernel)
    (user : (r.state n).cpu.CPL = 3) (le : n ≤ k) (covered : r.Covered (k+1)) :
    Tx.nicOffline KernelLinkMap.pinned (r.state k) ∧
    Tx.publishedCount r.obs k = Tx.emittedCount r.obs n + 1 ∧
    Tx.txDoorbellWrites (r.obs k) = [] := by
  obtain ⟨lt,offline,total,_⟩ := a.late user
  have kicked : Tx.txDoorbellWrites (r.obs j) ≠ [] := by rw [a.publish.2.2.2.2.1]; simp
  obtain ⟨p,i,g,_,quarantine⟩ :=
    (kernel.step r j (covered.mono (by omega))).authority.1 kicked
  have freeze : ∀ t, n ≤ t → r.Covered (t+1) →
      Tx.nicOffline KernelLinkMap.pinned (r.state t) →
      Tx.publishedCount r.obs t = Tx.emittedCount r.obs n + 1 →
      Tx.nicOffline KernelLinkMap.pinned (r.state (t+1)) ∧ Tx.txDoorbellWrites (r.obs t) = [] := by
    intro t bound cov off same
    rw [a.ordinal] at same
    have kept := quarantine t (Nat.le_trans (Nat.le_of_lt lt) bound) cov same off
    exact ⟨kept.1,kept.2.1⟩
  induction le with
  | refl => exact ⟨offline,total,(freeze n (Nat.le_refl _) covered offline total).2⟩
  | @step t le ih =>
    have prior := covered.mono (Nat.le_succ (t+1))
    obtain ⟨off,same,gone⟩ := ih prior
    have next := (freeze t le prior off same).1
    have eq : Tx.publishedCount r.obs (t+1) = Tx.emittedCount r.obs n + 1 := by
      rw [pubSucc,same,gone,List.length_nil,Nat.add_zero]
    exact ⟨next,eq,(freeze (t+1) (Nat.le.step le) covered next eq).2⟩

theorem Sent.finalDelivery (a : Sent r n j id f) (kernel : Kernel)
    (user : (r.state n).cpu.CPL = 3) (lt : n < k) (covered : r.Covered (k+1)) :
    (r.obs k).txFrames = [] := by
  have boundary := kernel.limit r (k+1) covered
  obtain ⟨_,total,gone⟩ := a.sealed kernel user (Nat.le_of_lt lt) covered
  rw [sentSucc,pubSucc,gone,List.length_nil,Nat.add_zero,total] at boundary
  have earlier := a.before lt
  exact List.length_eq_zero_iff.mp (by omega)

end JobChannel.HTTPS.Agent
