import Harness.Proofs.ProcessScrubProtectedErase
import Harness.Proofs.ProcessScrubAccessSpec
import Harness.Proofs.ProcessScrubPhysical
import Harness.Proofs.ProcessScrubObserved

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option backward.isDefEq.lazyWhnfCore true
namespace Harness.Proofs.ProcessScrub
open Harness.Spec.Headline Harness.Spec.ServiceSlot
open JobChannel.HTTPS.Agent JobChannel.HTTPS.Agent.ServiceElf
open JobChannel.HTTPS.Agent.ServiceElf.Transport
open Kernel.Spec.Machine
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3
attribute [local irreducible] Harness.Spec.Runtime.Run.state

theorem guardedErase {s u : Slot.CPU} (walk : HighMain.EraseWalk access accessSize s u) :
    GuardedErase s u := by
  induction walk with
  | nil => exact .nil _
  | cons step writes target _ ih => exact .cons step target writes ih

theorem accessThrough (advance : ServiceTrace.AdvanceThrough) (quiet : CertQuiet)
    (erase : EraseThrough) : AccessThrough := by
  intro r k t i s u v run visit launch step keep dest arg path clean endTls
  rcases advance run.horizon run.view run.forms step.service visit.lo visit.hi visit.here with
    ⟨retry,last⟩ | ⟨j,ij,_,retry,jt,before,after⟩
  · refine .inl ⟨fun l il lt => (Step.retry (k := k) (t := t) (retry l il lt)).1,
      Cut.quiet ?_⟩
    intro call
    exact quiet (last (ServiceObservable.serviceUser_iff.mp call.1)) step call
  · have arrival : serviceArrival r j ServiceSite.erase = true :=
      ServiceObservable.arrival_iff.mpr ⟨ServiceObservable.serviceUser_iff.mpr before.user,
        ServiceObservable.serviceUser_iff.mpr after.user,after.rip.trans dest⟩
    have current : Step r k t j := Step.ordinaryOf before after
      (fun h => (by decide : pcAt ServiceSite.erase ≠ pcAt ServiceSite.pageConsumed)
        (dest.symm.trans h)) (.inl keep.keep)
      (fun h => False.elim ((by decide : pcAt ServiceSite.erase ≠ pcAt ServiceSite.post)
        (dest.symm.trans h))) run.horizon jt (certLow step) keep.store
      (TlsEntrySp.Observation.offset after dest) step.service
    have extend {l : Nat} (tail : ServiceTrace.During (Regular r k t) (j+1) l) :
        ServiceTrace.During (Step r k t) i l := by
      intro m im ml
      rcases Nat.lt_trichotomy m j with early | rfl | late
      · exact (Step.retry (k := k) (t := t) (retry m im early)).1
      · exact current
      · exact (tail m late ml).1
    have kj := Nat.le_trans visit.lo ij
    rcases erase run.horizon run.view run.forms (guardedErase path) kj jt
        ⟨arrival,after,arg⟩ endTls with ⟨tail,stop⟩ | ⟨l,jl,lt,tail,back⟩
    · exact .inl ⟨extend tail,Cut.quiet stop⟩
    · have all := extend tail
      have il : i ≤ l := by omega
      obtain ⟨a,ka,ai,receipt⟩ := launch
      refine .inr ⟨l,il,lt,all,⟨Nat.le_trans visit.lo il,lt,back,?_,clean⟩,
        a,ka,Nat.lt_of_lt_of_le ai il,receipt⟩
      intro m km ml call
      rcases Nat.lt_or_ge m i with early | late
      · exact visit.history m km early call
      · exact (all m late ml).prior ml lt back.user call

end Harness.Proofs.ProcessScrub
