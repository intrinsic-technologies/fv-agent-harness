import Harness.Proofs.Guarantees.TokenReturn
import Harness.Spec.Headline.ApiToken
import Harness.Proofs.ProcessCut
import Harness.Proofs.ProcessKernel

namespace Harness.Proofs.Headline
open Harness.Spec.Headline JobChannel.HTTPS.Agent
open Kernel.Spec.Guarantees

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

theorem tokenAccess (kernel : JobChannel.HTTPS.Agent.Kernel) {r : KernelRun} {t : Nat}
    (files : ∀ j, r.Covered j → HostSecretIsolated r (userStart r j) (j - userStart r j))
    (cov : r.Covered t) : ApiTokenAccess r (userStart r t) t := by
  refine ⟨?_,?_,?_,?_⟩
  · intro _ token accepted
    simp only [ServiceElf.Main.bootKey,Page.launch,Page.consume,Page.parse] at accepted
    split at accepted
    · rename_i ok
      unfold Page.network at ok
      rw [Bool.and_eq_true, Bool.and_eq_true] at ok
      have valid := ok
      have page := of_decide_eq_true valid.1.1
      cases Option.some.inj accepted
      exact ⟨rfl,valid.2,page⟩
    · contradiction
  · rintro j lt p ⟨entry,_,o,file,regular⟩
    obtain ⟨le,first | ⟨_,none⟩⟩ := ProcessCut.start r j
    · have atPath := (files j (cov.mono (Nat.le_of_lt lt))).2.1 first.1
      rw [Nat.add_sub_of_le le] at atPath
      exact (atPath.2.2.2.2.2.2 entry.1).1 o regular file.2.2
    · exact none j (Nat.le_refl _) entry.1
  · intro j lt p entry read other l le next
    have transport := (kernel.confinement.transport r.signals).2 _ _ _ r.boot
    have h := transport.2.2 j (cov.mono (Nat.le_of_lt lt))
    have denial := (h.2.2.2.2.2.2.2 (cov.mono lt)).2.2.2.2.1
    have forbidden : ¬ Transport.service ProcessView.link r.state j :=
      fun service => other (Option.some.inj (entry.2.1.symm.trans service.2.1))
    exact denial p entry forbidden (.inr read) l next.order (cov.mono le)
      next.stop.1 next.stop.2 next.same
      (fun m lo hi user active => next.away m lo hi ⟨user,active⟩)
  · intro j lt call num mapped l le next
    obtain ⟨kj,first | ⟨_,none⟩⟩ := ProcessCut.start r j
    · obtain ⟨_,_,_,count,copy⟩ := ServiceElf.Transport.ServiceTrace.tokenReadsAtBoot
        first kj (cov.mono le) next call num mapped
      exact ⟨count,fun fit => ⟨(copy fit).1,(copy fit).2.1⟩⟩
    · exact (none j (Nat.le_refl _) next.start.1).elim

end Harness.Proofs.Headline
