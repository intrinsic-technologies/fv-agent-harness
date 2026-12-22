import Harness.Proofs.HighMainRejectEraseCall
import Harness.Proofs.HighMainWriteTraceSpec
import Harness.Proofs.HighMainCallsProtectedSpec
import Harness.Proofs.ProcessScrubAccessSpec
import Harness.Proofs.ProcessServiceCallsLive
import Harness.Proofs.ProcessTlsEntrySpEdges

set_option autoImplicit false
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.HighMain
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open _root_.Harness.Spec.Headline
open _root_.Harness.Proofs.ProcessScrub (AccessThrough ProtectedThrough)
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

variable {r : KernelRun} {k t i : Nat} {s u : Slot.CPU}

private def Launched (r : KernelRun) (k i : Nat) : Prop :=
  ∃ a, k ≤ a ∧ a < i ∧ serviceArrival r a ServiceSite.pageConsumed = true

private theorem later {j : Nat} (h : Launched r k i) (le : i ≤ j) : Launched r k j := by
  obtain ⟨a,ka,ai,entry⟩ := h
  exact ⟨a,ka,Nat.lt_of_lt_of_le ai le,entry⟩

private theorem along {Q : Nat → Prop} (ordinary : ProtectedThrough)
    (run : ServiceTrace.Run r k t) (visit : ServiceTrace.Visit r k t i s)
    (launch : Launched r k i) (walk : ProtectedWalk s u) (keep : KeepsScratch s u)
    (endAt : ∀ {j}, Boundary r (j+1) u → TlsEntrySp.Observation r j)
    (next : ∀ j, ServiceTrace.Visit r k t j u → Launched r k j → ServiceTrace.Stage r k t j Q) :
    ServiceTrace.Stage r k t i Q := by
  refine ServiceTrace.regularBind
    (ordinary run.horizon run.view run.forms walk visit.lo visit.hi visit.here endAt) ?_
  intro j lo hi steps here
  exact next j (visit.transport lo hi (fun n a b => (steps n a b).1) here (keep visit.scratch))
    (later launch lo)

private theorem across {Q : Nat → Prop} (ordinary : ProtectedThrough) (access : AccessThrough)
    (run : ServiceTrace.Run r k t) (visit : ServiceTrace.Visit r k t i s)
    (launch : Launched r k i) (wipe : AccessWipe s u)
    (endAt : ∀ {j}, Boundary r (j+1) u → TlsEntrySp.Observation r j)
    (next : ∀ j, ServiceTrace.Visit r k t j u → Launched r k j → ServiceTrace.Stage r k t j Q) :
    ServiceTrace.Stage r k t i Q := by
  obtain ⟨a,b,c,pre,step,safe,site,arg,body,post,left,mid,right⟩ := wipe
  refine along ordinary run visit launch pre left
    (fun {_} dest => TlsEntrySp.Observation.next dest step) ?_
  intro j v receipt
  refine ServiceTrace.Through.bind
    (access run v receipt step safe site.ip arg body (mid v.scratch)
      (fun {_} dest => TlsEntrySp.Observation.walk dest post.walk (fun last => endAt last))) ?_
  rintro l _ _ _ ⟨w,seen⟩
  exact along ordinary run w seen post right endAt next

theorem traceCleanup (ordinary : ProtectedThrough) (access : AccessThrough)
    (leave : ProtectedLeave) (exit : ServiceTrace.Exit) : ServiceTrace.Cleanup := by
  intro r k t i root s rc run visit launch clean
  obtain ⟨u,wipe,stop⟩ := leave clean
  exact across ordinary access run visit launch wipe
    (fun {_} dest => TlsEntrySp.Observation.offset dest stop.site.ip)
    fun _ v seen => exit run v seen stop

private theorem traceFailure (ordinary : ProtectedThrough) (access : AccessThrough)
    (write : FailureWriteTrace) (back : ProtectedFailureBack) (clean : ServiceTrace.Cleanup)
    {root o : Slot.CPU} {ret : Nat} (run : ServiceTrace.Run r k t)
    (live : ServiceTrace.Live r k t i s) (wipe : AccessWipe s u)
    (send : Code.Failure.Sending root s o u ret) : ServiceTrace.Terminal r k t i := by
  obtain ⟨a,ka,ai,entry,_⟩ := live.launch
  refine across ordinary access run live.toVisit ⟨a,ka,ai,entry⟩ wipe
    (fun {_} dest => TlsEntrySp.Observation.offset dest send.here.ip) ?_
  intro j visit seen
  refine ServiceTrace.Through.bind (write run visit seen send) ?_
  rintro l lo _ _ ⟨x,v,caller,site⟩
  obtain ⟨y,path,done,keep⟩ := back caller site
  exact along ordinary run v (later seen lo) path keep
    (fun {_} dest => TlsEntrySp.Observation.offset dest done.here.ip)
    fun _ w receipt => clean run w receipt done

theorem traceRejected (ordinary : ProtectedThrough) (access : AccessThrough)
    (calls : ProtectedCalls) (start : ProtectedFailureStart) (write : FailureWriteTrace)
    (back : ProtectedFailureBack) (clean : ServiceTrace.Cleanup) : ServiceTrace.Rejected := by
  rintro r k t i root s run live ⟨_,ctx,site,status⟩
  have stack := ctx.stack
  obtain ⟨o,path,call,keep⟩ := calls.rejectCall (n := 5) (ctx.base.saved site (by decide))
    (Nat.le_trans (by decide) stack.1)
  obtain ⟨u,wipe,send,_⟩ := start ctx call keep (.inl ⟨rfl,status⟩)
  have dist := call.distance
  have scratch : KeepsScratch s o := fun h => h.move call.delta (by omega)
  exact traceFailure ordinary access write back clean run live (wipe.prepend path scratch) send

theorem traceInvalid (ordinary : ProtectedThrough) (access : AccessThrough)
    (calls : ProtectedCalls) (start : ProtectedFailureStart) (write : FailureWriteTrace)
    (back : ProtectedFailureBack) (clean : ServiceTrace.Cleanup) : ServiceTrace.Invalid := by
  intro r k t i root s book run live ctx site
  have stack := ctx.stack
  obtain ⟨o,path,call,keep⟩ := calls.invalidCall (n := 5) (ctx.base.saved site (by decide))
    (Nat.le_trans (by decide) stack.1)
  obtain ⟨u,wipe,send,_⟩ := start ctx call keep (.inr rfl)
  have dist := call.distance
  have scratch : KeepsScratch s o := fun h => h.move call.delta (by omega)
  exact traceFailure ordinary access write back clean run live (wipe.prepend path scratch) send

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighMain
