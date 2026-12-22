import Harness.Proofs.ProcessScrubStackWalk
import Harness.Proofs.ProcessScrubCleanHelper
import Harness.Proofs.LibFootAbove

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
set_option backward.isDefEq.lazyWhnfCore true

namespace Harness.Proofs.ProcessScrub
open Harness.Spec.Headline Harness.Spec.ServiceSlot
open Harness.Spec.ServiceSecurity (slotCpu)
open JobChannel.HTTPS.Agent JobChannel.HTTPS.Agent.ServiceElf
open JobChannel.HTTPS.Agent.ServiceElf.Transport
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3
attribute [local irreducible] Harness.Spec.Runtime.Run.state

def StackStep (P : Nat → Prop) (r : KernelRun) (top j : Nat) : Prop :=
  P j ∧ LibFoot.Above r j (j+1) top

variable {r : KernelRun} {k i t top : Nat} {s u : Slot.CPU}

private theorem stackSteps (advance : ServiceTrace.AdvanceThrough) (quiet : CertQuiet)
    (zone : SiteScope) (P : Nat → Prop)
    (plain : ∀ {a b : Slot.CPU}, CertStep (zone := zone) a b → CertStep (zone := SiteScope.all) a b)
    (forget : ∀ {a b : Slot.CPU}, ProtectedWalk (zone := zone) a b → ProtectedWalk (zone := SiteScope.all) a b)
    (record : ∀ {a b : Slot.CPU} {m : Nat}, CertStep (zone := zone) a b →
      (serviceUser r m = true → Boundary r m a) → HelperStep r k t m → P m)
    (p : Horizon r k t) (view : ViewAt r k t) (forms : ExecutesForms r t)
    (walk : ProtectedWalk (zone := zone) s u) (stable : StableWalk top s u)
    (away : s.RIP ≠ pcAt ServiceSite.post) (ki : k ≤ i) (it : i ≤ t) (b : Boundary r i s)
    (endTls : ∀ {j}, Boundary r (j+1) u → TlsEntrySp.Observation r j) :
    ServiceTrace.Through (StackStep P r top) (HelperCut r) i t
      fun l => Boundary r l u := by
  revert stable away ki it b endTls
  induction walk generalizing i with
  | nil =>
    intro _ _ _ it b _
    exact .inr ⟨i,Nat.le_refl _,it,fun _ lo hi => False.elim (by omega),b⟩
  | @cons s u v marked safe target rest ih =>
    intro saved away ki it b endTls
    cases saved with
    | nil => exact .inr ⟨i,Nat.le_refl _,it,fun _ lo hi => False.elim (by omega),b⟩
    | cons direct kept tail =>
      cases JobChannel.CoreTransfer.deterministic (CertStep.next (zone := zone) marked) direct
      have step := plain marked
      have retried {m : Nat} (h : ServiceTrace.Retry r s m) : StackStep P r top m := by
        constructor
        · have hs : HelperStep r k t m := HelperStep.retry h step
          exact record marked (fun user => (h (ServiceObservable.serviceUser_iff.mp user)).1) hs
        · refine LibFoot.Above.one ?_ (fun pre => (h (ServiceObservable.serviceUser_iff.mp pre)).2.1)
          intro pre post
          exact ((h (ServiceObservable.serviceUser_iff.mp pre)).2.2.1
            (ServiceObservable.serviceUser_iff.mp post)).elim
      rcases advance p view forms (CertStep.service (zone := SiteScope.all) step) ki it b with
        ⟨retry,last⟩ | ⟨j,ij,_,retry,jt,before,after⟩
      · exact .inl ⟨fun m im mt => retried (retry m im mt),
          HelperCut.ofStep quiet step away last⟩
      · have append {l : Nat} (later : ServiceTrace.During (StackStep P r top) (j+1) l) :
            ServiceTrace.During (StackStep P r top) i l := by
          intro m im ml
          rcases Nat.lt_trichotomy m j with early | rfl | late
          · exact retried (retry m im early)
          · refine ⟨record marked (fun _ => before) (HelperStep.ordinary before after safe target p jt step
              (TlsEntrySp.Observation.walk after
                (ProtectedWalk.walk (zone := SiteScope.all) (forget rest)) (fun dest => endTls dest))),
              LibFoot.Above.one ?_ ?_⟩
            · intro _ _ x hx
              exact (after.projection.bytes x).trans
                ((kept x hx).trans (before.projection.bytes x).symm)
            · intro _ call
              exact (by decide : (3 : Int) ≠ 0) (after.user.1.symm.trans call.2.2.1)
          · exact later m late ml
        rcases ih (i := j+1) tail target.2.1 (by omega) jt after endTls with
          ⟨later,stop⟩ | ⟨l,jl,lt,later,back⟩
        · exact .inl ⟨append later,stop⟩
        · exact .inr ⟨l,by omega,lt,append later,back⟩

theorem helperCleanStackSteps (advance : ServiceTrace.AdvanceThrough) (quiet : CertQuiet)
    (p : Horizon r k t) (view : ViewAt r k t) (forms : ExecutesForms r t)
    (walk : CleanProtectedWalk s u) (stable : StableWalk top s u)
    (away : s.RIP ≠ pcAt ServiceSite.post) (ki : k ≤ i) (it : i ≤ t) (b : Boundary r i s)
    (endTls : ∀ {j}, Boundary r (j+1) u → TlsEntrySp.Observation r j) :
    ServiceTrace.Through (StackStep (CleanHelperStep r k t) r top) (HelperCut r) i t
      fun l => Boundary r l u := by
  refine stackSteps advance quiet SiteScope.noFill (CleanHelperStep r k t)
    (fun h => CleanProtectedWalk.step h) (fun h => CleanProtectedWalk.forget h)
    ?_ p view forms walk stable away ki it b endTls
  intro a v m edge here helper
  exact ⟨helper,fun user eq => CleanProtectedWalk.miss edge ((here user).rip.symm.trans eq)⟩

theorem helperCleanStackThrough (advance : ServiceTrace.AdvanceThrough) (quiet : CertQuiet)
    (p : Horizon r k t) (view : ViewAt r k t) (forms : ExecutesForms r t)
    (walk : CleanProtectedWalk s u) (stable : StableWalk top s u)
    (away : s.RIP ≠ pcAt ServiceSite.post) (ki : k ≤ i) (it : i ≤ t) (b : Boundary r i s)
    (endTls : ∀ {j}, Boundary r (j+1) u → TlsEntrySp.Observation r j) :
    ServiceTrace.Through (HelperStep r k t) (HelperCut r) i t
      fun l => Boundary r l u ∧ CleanLow r i l ∧ LibFoot.Above r i l top := by
  rcases helperCleanStackSteps advance quiet p view forms walk stable away ki it b endTls with
    ⟨steps,stop⟩ | ⟨l,il,lt,steps,back⟩
  · exact .inl ⟨fun j lo hi => (steps j lo hi).1.1,stop⟩
  · refine .inr ⟨l,il,lt,fun j lo hi => (steps j lo hi).1.1,back,?_,
      fun j lo hi => (steps j lo hi).2 j (Nat.le_refl _) (Nat.lt_succ_self _)⟩
    intro j lo hi user
    have edge := (steps j lo hi).1
    exact ⟨edge.1.below user,edge.2 user⟩

end Harness.Proofs.ProcessScrub
