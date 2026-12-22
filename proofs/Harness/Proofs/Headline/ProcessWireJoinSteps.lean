import Harness.Proofs.Headline.ProcessWireJoinForms
import Harness.Proofs.Headline.ProcessWireJoinRoute
import Harness.Proofs.ProcessTransportCursorReceipt

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport

open Kernel.Spec.PacketFilter
open _root_.Harness.Spec.Headline _root_.Harness.Proofs.Headline.Transport
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

theorem Segments.finish {r : KernelRun} {k t : Nat} {cfg : FilterConfig}
    {P : Nat → Socket → Slot.CPU → Prop}
    (segments : Segments r k t cfg P) (horizon : Horizon r k t)
    {n : Nat} {z : Socket} {s : Slot.CPU}
    (link : Linked r k n t cfg z s) (current : P n z s) : WireFromTls r t := by
  suffices go : ∀ fuel a y u, t ≤ k+a+fuel → Linked r k a t cfg y u →
      P a y u → WireFromTls r t from
    go (t - (k+n)) n z s (by omega) link current
  intro fuel
  induction fuel with
  | zero =>
    intro a y u bound here _
    exact here.finish horizon.kernel horizon.cov horizon.first (by have := here.bound; omega)
  | succ fuel ih =>
    intro a y u bound here active
    rcases Nat.lt_or_eq_of_le here.bound with lt | stop
    · rcases segments lt here active with done | ⟨m,w,v,later,next,again⟩
      · exact done
      · exact ih m w v (by omega) next again
    · exact here.finish horizon.kernel horizon.cov horizon.first stop

open Kernel.Spec.Guarantees (FirstUser)
open JobChannel.Controller (Edition)
open Slot.ProcessLaunch (ServiceStartup)

theorem Horizon.wireOfRoute {r : KernelRun} {ed : Edition} {k t : Nat}
    (cut : Horizon r k t) (pin : PinnedRun r ed) (lib : TlsLibraryContractAt r t)
    (schedule : FirstUser r.state k → ViewAt r k t)
    (returns : _root_.Kernel.Proofs.Direct.ProcessSwitch.AnswerReturns
      r.world r.env r.signals r.initial)
    (startup : ServiceStartup) (init : GuestCursor)
    (sites : ServiceForms) (route : ServiceRoute) : WireFromTls r t := by
  rcases init cut startup pin.1 with done | ⟨_,first,s,guest,links,access,socket⟩
  · exact done
  have view := schedule first
  obtain ⟨cfg,P,beginning,steps⟩ := route pin cut first view lib (sites cut view)
    (cut.dispatches view) (cut.sendReturns returns) guest access socket
  exact steps.finish cut (links cfg) beginning

end JobChannel.HTTPS.Agent.ServiceElf.Transport
