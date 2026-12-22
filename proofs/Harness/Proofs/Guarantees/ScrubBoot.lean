import Harness.Proofs.Guarantees.ServiceBoot
import Harness.Proofs.ProcessTransportColdLaunch
import Harness.Proofs.Headline.ProcessWireJoinForms
import Harness.Proofs.ProcessTransportCursorLaunch
import Harness.Proofs.Guarantees.KernelClauses
import Harness.Proofs.ProcessScrubAssembly
import Harness.Proofs.HighMainBootAssembly

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
set_option backward.isDefEq.lazyWhnfCore true

namespace Harness.Proofs.ProcessScrub
open Harness.Spec.Headline
open JobChannel.HTTPS.Agent.ServiceElf.Transport
open JobChannel.HTTPS.Agent.ServiceElf.Slot.ProcessLaunch (serviceStartup)
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

attribute [local irreducible] Harness.Spec.Runtime.Run.state

theorem launchesAtTlsCuts (views : ServiceTrace.ViewAtTlsCut) (token : HighMain.TokenReturn)
    (once : PageOnce) : Launches := by
  intro r ed pin k t first le cov tls a lo lt seen
  have start : k = userStart r t := by
    rcases (ProcessCut.start r t).2 with found | ⟨_,none⟩
    · rcases Nat.lt_trichotomy k (userStart r t) with early | same | late
      · exact (found.2 k early first.1).elim
      · exact same
      · exact (first.2 _ late found.1).elim
    · exact (none k le first.1).elim
  have p : Horizon r k t := ⟨Headline.pinned,cov,start⟩
  have view : ViewAt r k t := by
    rw [start]
    exact views pin cov (start ▸ first) tls
  have launch := serviceStartup (r := r) pin.1 first
  obtain ⟨s,g⟩ := launch.guest
  have before : Boundary r k s :=
    ⟨launch.visit.1,launch.clear,launch.root,launch.mapped,g.agree _⟩
  have page : HighMain.BootPage :=
    @HighMain.bootPage HighMain.frame HighMain.calls HighPage.consume HighPage.guarded
  obtain ⟨root,plan⟩ := ColdTrace.boot coldTrace page g
  rcases ServiceTrace.coldThrough ServiceTrace.advanceThrough certQuiet token p view
      (Headline.physicalServiceForms p view) g before plan with
      ⟨_,_,early⟩ | ⟨i,_,it,_,v,⟨u,run,_⟩,after,j,jlo,eq,hit⟩
  · exact (early a lo lt seen).elim
  subst i
  rcases Nat.lt_trichotomy j a with early | same | late
  · have absent := once r ed pin k t first le cov tls j a jlo early lt hit
    exact (Bool.false_ne_true (absent.symm.trans seen)).elim
  · subst j
    exact ⟨root,u,v,run,after.projection⟩
  · have absent := once r ed pin k t first le cov tls a j lo late it seen
    exact (Bool.false_ne_true (absent.symm.trans hit)).elim

end Harness.Proofs.ProcessScrub
