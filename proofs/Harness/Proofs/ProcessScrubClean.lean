import Harness.Proofs.ProcessScrubPhysical
import Harness.Proofs.ProcessScrubCleanWalk
import Harness.Proofs.ProcessServiceCallsAdvance

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option backward.isDefEq.lazyWhnfCore true

namespace Harness.Proofs.ProcessScrub
open Harness.Spec.Headline
open Harness.Spec.ServiceSlot (pcAt)
open Harness.Spec.ServiceSecurity (slotCpu)
open JobChannel.HTTPS.Agent JobChannel.HTTPS.Agent.ServiceElf
open JobChannel.HTTPS.Agent.ServiceElf.Transport
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

attribute [local irreducible] Harness.Spec.Runtime.Run.state

variable {r : KernelRun} {k i j t : Nat} {s u : Slot.CPU}

private theorem cleanSource (here : Boundary r j s) (low : s.RIP.toNat < 0x100004c6e)
    (miss : s.RIP ≠ pcAt 0x90) :
    (slotCpu r j).RIP.toNat < 0x100004c6e ∧ (slotCpu r j).RIP ≠ pcAt 0x90 := by
  have rip : (slotCpu r j).RIP = s.RIP := here.rip
  rw [rip]
  exact ⟨low,miss⟩

private theorem cleanEdge (advance : ServiceTrace.AdvanceThrough)
    (p : Horizon r k t) (view : ViewAt r k t) (forms : ExecutesForms r t)
    (step : ServiceStep s u) (target : ProtectedTarget u) (keep : ProtectedWrite s u)
    (low : s.RIP.toNat < 0x100004c6e)
    (miss : s.RIP ≠ pcAt 0x90) (ki : k ≤ i) (it : i ≤ t) (b : Boundary r i s)
    (endTls : ∀ {j}, Boundary r j s → Boundary r (j+1) u → TlsEntrySp.Observation r j)
    (quiet : Boundary r t s → ¬ AtCall r t) :
    ServiceTrace.Through
      (fun j => Regular r k t j ∧
        (serviceUser r j = true → (slotCpu r j).RIP.toNat < 0x100004c6e ∧ (slotCpu r j).RIP ≠ pcAt 0x90))
      (fun j => ¬ AtCall r j) i t
      fun l => ∃ j, i ≤ j ∧ j+1 = l ∧ Boundary r j s ∧ Boundary r l u := by
  have retryClean {m : Nat} (h : ServiceTrace.Retry r s m) :
      Regular r k t m ∧
        (serviceUser r m = true → (slotCpu r m).RIP.toNat < 0x100004c6e ∧ (slotCpu r m).RIP ≠ pcAt 0x90) :=
    ⟨Step.retry h,fun user => cleanSource (h (ServiceObservable.serviceUser_iff.mp user)).1 low miss⟩
  rcases advance p view forms step ki it b with
    ⟨retry,last⟩ | ⟨j,ij,_,retry,jt,before,after⟩
  · refine .inl ⟨fun m im mt => retryClean (retry m im mt),?_⟩
    intro call
    exact quiet (last (ServiceObservable.serviceUser_iff.mp call.1)) call
  · refine .inr ⟨j+1,by omega,jt,?_,j,ij,rfl,before,after⟩
    intro m im mj
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ mj) with eq | lt
    · subst m
      exact ⟨Step.protectedOf before after target (.inl keep.keep) p jt low keep.store
        (endTls before after) step,fun _ => cleanSource before low miss⟩
    · exact retryClean (retry m im lt)

theorem serviceCallCleanThrough (advance : ServiceTrace.AdvanceThrough) (quiet : ServiceQuiet)
    {r : KernelRun} {k i t : Nat} {s u : Slot.CPU}
    (p : Horizon r k t) (view : ViewAt r k t) (forms : ExecutesForms r t)
    (step : ServiceStep s u) (target : ProtectedTarget u) (keep : ProtectedWrite s u)
    (low : s.RIP.toNat < 0x100004c6e)
    (miss : s.RIP ≠ pcAt 0x90) (ki : k ≤ i) (it : i ≤ t) (b : Boundary r i s)
    (endTls : ∀ {j}, Boundary r j s → Boundary r (j+1) u → TlsEntrySp.Observation r j) :
    ServiceTrace.Through
      (fun j => Regular r k t j ∧
        (serviceUser r j = true → (slotCpu r j).RIP.toNat < 0x100004c6e ∧ (slotCpu r j).RIP ≠ pcAt 0x90))
      (fun j => ¬ AtCall r j) i t
      fun l => ∃ j, i ≤ j ∧ j+1 = l ∧ Boundary r j s ∧ Boundary r l u :=
  cleanEdge advance p view forms step target keep low miss ki it b endTls (fun h => quiet h step low)

theorem serviceCleanThrough (advance : ServiceTrace.AdvanceThrough) (quiet : ServiceQuiet)
    {r : KernelRun} {k i t : Nat} {s u : Slot.CPU}
    (p : Horizon r k t) (view : ViewAt r k t) (forms : ExecutesForms r t)
    (step : ServiceStep s u) (target : ProtectedTarget u) (keep : ProtectedWrite s u)
    (low : s.RIP.toNat < 0x100004c6e)
    (miss : s.RIP ≠ pcAt 0x90) (ki : k ≤ i) (it : i ≤ t) (b : Boundary r i s)
    (endTls : ∀ {j}, Boundary r (j+1) u → TlsEntrySp.Observation r j) :
    ServiceTrace.Through
      (fun j => Regular r k t j ∧
        (serviceUser r j = true → (slotCpu r j).RIP.toNat < 0x100004c6e ∧ (slotCpu r j).RIP ≠ pcAt 0x90))
      (fun j => ¬ AtCall r j) i t fun l => i < l ∧ Boundary r l u := by
  rcases serviceCallCleanThrough advance quiet p view forms step target keep low miss ki it b
      (fun _ dest => endTls dest) with cut | ⟨l,il,lt,steps,j,ij,eq,_,back⟩
  · exact .inl cut
  · exact .inr ⟨l,il,lt,steps,by omega,back⟩

theorem protectedCleanThrough (advance : ServiceTrace.AdvanceThrough) (quiet : CertQuiet)
    {r : KernelRun} {k i t : Nat} {s u : Slot.CPU}
    (p : Horizon r k t) (view : ViewAt r k t) (forms : ExecutesForms r t)
    (walk : CleanProtectedWalk s u) (ki : k ≤ i) (it : i ≤ t) (b : Boundary r i s)
    (endTls : ∀ {j}, Boundary r (j+1) u → TlsEntrySp.Observation r j) :
    ServiceTrace.Through
      (fun j => Regular r k t j ∧
        (serviceUser r j = true → (slotCpu r j).RIP.toNat < 0x100004c6e ∧ (slotCpu r j).RIP ≠ pcAt 0x90))
      (fun j => ¬ AtCall r j) i t fun l => Boundary r l u := by
  revert ki it b endTls
  induction walk generalizing i with
  | nil =>
    intro _ it b _
    exact .inr ⟨i,Nat.le_refl _,it,ServiceTrace.During.empty,b⟩
  | cons scopedEdge keep target tail ih =>
    intro ki it b endTls
    have step := CleanProtectedWalk.step scopedEdge
    have edge := cleanEdge advance p view forms step.service target keep (certLow step)
      (CleanProtectedWalk.miss scopedEdge) ki it b
      (fun _ dest => TlsEntrySp.Observation.walk dest (CleanProtectedWalk.forget tail).walk (fun last => endTls last))
      (fun here => quiet here step)
    apply ServiceTrace.Through.bind edge
    rintro l il lt _ ⟨_,_,_,_,after⟩
    exact ih (i := l) (Nat.le_trans ki il) lt after endTls

end Harness.Proofs.ProcessScrub
