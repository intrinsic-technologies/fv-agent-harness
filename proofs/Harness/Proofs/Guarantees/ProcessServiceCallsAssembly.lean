import Harness.Proofs.ProcessServiceCallsAssembly
import Harness.Proofs.Guarantees.KernelClauses

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.ServiceTrace
open Kernel.Spec.Guarantees
open _root_.Harness.Spec.Headline _root_.Harness.Proofs.Headline.Transport
open _root_.Harness.Proofs.ProcessScrub (Step Cut)
open X86Proofs
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

attribute [local irreducible] _root_.Harness.Spec.Runtime.Run.state

theorem observedFromPrior (views : ViewFromPrior)
    (startup : Slot.ProcessLaunch.ServiceStartup) (forms : ServiceForms)
    (boot : Boot) (read : Read) (request : Request) (post : Post)
    (resume : Resume) (reply : Reply) : _root_.Harness.Proofs.ProcessScrub.Observed := by
  intro r ed pin k t first le cov tls
  have launch := startup (r := r) pin.1 first
  obtain ⟨s,guest⟩ := launch.guest
  have here : Boundary r k s :=
    ⟨launch.visit.1,launch.clear,launch.root,launch.mapped,guest.agree _⟩
  suffices allCuts : ∀ n, n ≤ t → k ≤ n → r.Covered n → During (Step r k n) k n ∧ Cut r k n from
    allCuts t (Nat.le_refl _) le cov
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro nt bound covered
    have eq := ViewAtCut.firstIndex first bound
    have p : Horizon r k n := ⟨_root_.Harness.Proofs.Headline.pinned,covered,eq⟩
    have earlier : ∀ j, k ≤ j → j < n → During (Step r k j) k j :=
      fun j lo hi => (ih j hi (Nat.le_trans (Nat.le_of_lt hi) nt) lo (covered.mono (Nat.le_of_lt hi))).1
    have view : ViewAt r k n := views pin covered first bound earlier
    have run : Run r k n := ⟨⟨ed,pin⟩,p,first,view,tls.mono nt,forms p view,p.dispatches view,
      earlier⟩
    exact assembly boot read request post resume reply run guest here

end JobChannel.HTTPS.Agent.ServiceElf.Transport.ServiceTrace
