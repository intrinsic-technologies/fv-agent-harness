import Harness.Proofs.Guarantees.AuthorizeSpec
import Harness.Proofs.Guarantees.AuthorizeHistory
import Harness.Proofs.Guarantees.AuthorizeRunSpec
import Harness.Proofs.OfflineSpec
import Harness.Proofs.ProcessCut
import Harness.Proofs.ProcessJournal
import Harness.Proofs.ServiceObservableCases

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000
set_option backward.isDefEq.lazyWhnfCore true
namespace Harness.Proofs.Headline

open Harness.Spec.Headline JobChannel.HTTPS.Agent
open JobChannel.HTTPS.Agent.ServiceElf.Transport (ViewAt)
open Harness.Proofs.ServiceObservable

attribute [local irreducible] ServiceElf.Main.bootKey

private theorem pipeFrames {r : KernelRun} {k n : Nat}
    (run : ServiceElf.Transport.HighMain.Run r k (k+n)) : Pipes.Frames r k n := by
  have view := run.view
  unfold ViewAt at view
  rw [Nat.add_sub_cancel_left] at view
  have init : Open (r.state k).cpu.external := by
    apply (BootInduct.launch run.horizon.kernel run.first).opened
    intro i hi
    unfold cap
    rw [Harness.Spec.Runtime.Roles.procAddr_eq]
    exact view.launch.unused i hi
  exact (Pipes.checked_of_journal (r := r) init view.journal).frames

theorem authorizedAtCuts (runs : OnlineHistory.RunsAtCuts) (offline : OfflineAtCuts)
    (retained : Retained) (online : KeyedPath) : AuthorizedAtCuts := by
  intro r ed run t cov tls
  cases boot : ServiceElf.Main.bootKey r (userStart r t) with
  | none => exact (offline r ed run t cov boot).1
  | some key =>
    obtain ⟨_,first | ⟨eq,_⟩⟩ := ProcessCut.start r t
    · have here : TlsLibraryContractAt r (userStart r t + (t - userStart r t)) := by
        rwa [Nat.add_sub_of_le (ProcessCut.start r t).1]
      have path := online r ed run _ _ first (ProcessCut.covered cov) here key boot
      have active := runs run first (ProcessCut.covered cov) here
      have posts := path.posts retained (pipeFrames active) rfl
      exact online_authorized boot posts.1 posts.2
    · apply online_authorized boot
      · rw [eq,Nat.sub_self]
        exact True.intro
      · rw [eq,Nat.sub_self]
        exact Nat.zero_le _

end Harness.Proofs.Headline
