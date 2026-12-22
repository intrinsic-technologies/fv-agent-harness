import Harness.Proofs.Guarantees.HttpRouteParsed
import Harness.Proofs.Guarantees.HttpRouteRun

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 700000
set_option backward.isDefEq.lazyWhnfCore true
namespace Harness.Proofs.ServiceObservable.HttpRoute

open Harness.Spec.Headline Harness.Proofs.Headline.Transport
open JobChannel (Bytes)
open JobChannel.HTTPS.Agent JobChannel.HTTPS.Agent.ServiceElf
open JobChannel.HTTPS.Agent.ServiceElf.Transport
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

variable {r : KernelRun} {k m n j l : Nat} {key wire raw : Bytes}
    {earlier : List TlsExchange} {x : TlsExchange} {s u : Slot.CPU} {z : Socket}

theorem Current.stop (h : Current r k n (k+m) key wire earlier) (le : m ≤ n)
    (calls : PostCallsExit r (k+m) (k+n)) : Outcome r k n m key wire earlier s := by
  obtain ⟨x,record,tick,body,order⟩ := h
  exact ⟨n,x,le,Nat.le_refl _,record,tick,body,order,.inl ⟨rfl,calls⟩⟩

theorem Current.cut (h : Current r k j (k+m) key wire earlier)
    (lo : m ≤ j) (hi : j ≤ n) (prior : PostCalls r (k+m) (k+j))
    (halt : JournalQuiet r (k+j) (k+n) ∧ PostCalls r (k+j) (k+n)) :
    Outcome r k n m key wire earlier s :=
  (h.quiet hi halt.1).stop (Nat.le_trans lo hi) (.ofLive (prior.append halt.2))

theorem restart {start : Nat}
    (link : JournalLinked start r k l (k+n) (AppWalk.config r k) z u) :
    JournalLinked (k+l) r k l (k+n) (AppWalk.config r k) z u :=
  ⟨link.toBoundary,link.reach,link.bound,fun _ lo hi => by omega,.empty⟩

theorem BeforeCleanup.complete (h : BeforeCleanup r k m j key wire earlier x raw)
    (fresh : tlsAttempts r k m = earlier ++ [{tick := k+m, body := wire}])
    (lo : m ≤ j) (lt : j < l) (prior : PostCalls r (k+m) (k+j))
    (link : JournalLinked (k+j) r k l (k+n) (AppWalk.config r k) z u)
    (src : serviceUser r (k+l-1) = true) (back : AppWalk.PostReturn s u z raw) :
    Outcome r k n m key wire earlier s := by
  have stop : k+l = k+l-1+1 := by omega
  have silent : JournalQuiet r (k+j) (k+l-1+1) := by rw [← stop]; exact link.quiet
  have dest : Boundary r (k+l-1+1) u := by rw [← stop]; exact link.toBoundary
  obtain ⟨record,parsed⟩ := h.finish fresh (by omega) stop silent src dest back.toPostBack
  exact ⟨l,x,by omega,Nat.le_of_add_le_add_left link.bound,record,h.tick,h.body,h.order,
    .inr ⟨z,u,raw,by omega,prior.append link.calls,restart link,back,parsed⟩⟩

end Harness.Proofs.ServiceObservable.HttpRoute
