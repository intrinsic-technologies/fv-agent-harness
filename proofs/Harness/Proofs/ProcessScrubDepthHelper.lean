import Harness.Proofs.ProcessScrubDepthWalk
import Harness.Proofs.ProcessScrubStackHelper
import Harness.Proofs.ProcessServiceCallsAdvance

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
set_option backward.isDefEq.lazyWhnfCore true

namespace Harness.Proofs.ProcessScrub
open Harness.Spec.Headline Harness.Spec.ServiceSlot
open Harness.Spec.ServiceSecurity (slotCpu)
open JobChannel.HTTPS.Agent JobChannel.HTTPS.Agent.ServiceElf
open JobChannel.HTTPS.Agent.ServiceElf.Transport
open Kernel.Spec.Machine (stackPtr)
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3
attribute [local irreducible] Harness.Spec.Runtime.Run.state

variable {r : KernelRun} {k i t top : Nat} {s u : Slot.CPU}

private theorem sourceDepth {j : Nat} (before : Boundary r j s)
    (le : (stackPtr s).toNat ≤ top) : (stackPtr (slotCpu r j)).toNat ≤ top :=
  Nat.le_trans (Nat.le_of_eq (congrArg BitVec.toNat before.projection.sp)) le

theorem depthSegment (advance : ServiceTrace.AdvanceThrough)
    (p : Horizon r k t) (view : ViewAt r k t) (forms : ExecutesForms r t)
    (walk : CertWalk s u) (depth : DepthWalk top s u)
    (ki : k ≤ i) (it : i ≤ t) (b : Boundary r i s) :
    ServiceTrace.Segment
      (fun q => serviceUser r q = true → (stackPtr (slotCpu r q)).toNat ≤ top) i t
      fun l => Boundary r l u := by
  revert depth ki it b
  induction walk generalizing i with
  | nil =>
    intro _ _ it b
    exact .inr ⟨i,Nat.le_refl _,it,.empty,b⟩
  | @cons s u v step _ ih =>
    intro depth ki it b
    cases depth with
    | nil => exact .inr ⟨i,Nat.le_refl _,it,.empty,b⟩
    | cons direct le tail =>
      cases JobChannel.CoreTransfer.deterministic step.next direct
      have retry {j : Nat} (h : ServiceTrace.Retry r s j) (user : serviceUser r j = true) :
          (stackPtr (slotCpu r j)).toNat ≤ top :=
        sourceDepth (h (ServiceObservable.serviceUser_iff.mp user)).1 le
      rcases advance p view forms step.service ki it b with
        ⟨later,_⟩ | ⟨j,ij,_,later,jt,before,after⟩
      · exact .inl fun q iq qt => retry (later q iq qt)
      · apply ServiceTrace.Segment.prepend (i := i)
          (ih (i := j+1) tail (by omega) jt after) (by omega)
        intro q iq qj
        rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ qj) with rfl | early
        · exact fun _ => sourceDepth before le
        · exact retry (later q iq early)

variable {limit : Nat}

private theorem retainDepth {P : Nat → Prop}
    (steps : ServiceTrace.Through (StackStep P r top) (HelperCut r) i t
      fun l => Boundary r l u)
    (depth : ServiceTrace.Segment
      (fun q => serviceUser r q = true → (stackPtr (slotCpu r q)).toNat ≤ limit) i t
      fun l => Boundary r l u) :
    ServiceTrace.Through P (HelperCut r) i t fun l =>
      Boundary r l u ∧
      ServiceTrace.During (fun q => serviceUser r q = true →
        (stackPtr (slotCpu r q)).toNat ≤ limit) i l ∧ LibFoot.Above r i l top := by
  rcases steps with ⟨kept,stop⟩ | ⟨l,il,lt,kept,back⟩
  · exact .inl ⟨fun q iq qt => (kept q iq qt).1,stop⟩
  have shared : ∃ m, i ≤ m ∧ m ≤ l ∧ Boundary r m u ∧
      ServiceTrace.During (fun q => serviceUser r q = true →
        (stackPtr (slotCpu r q)).toNat ≤ limit) i m := by
    rcases depth with all | ⟨m,im,_,all,dest⟩
    · exact ⟨l,il,Nat.le_refl _,back,fun q iq ql => all q iq (Nat.lt_of_lt_of_le ql lt)⟩
    · rcases Nat.le_total m l with ml | lm
      · exact ⟨m,im,ml,dest,all⟩
      · exact ⟨l,il,Nat.le_refl _,back,fun q iq ql => all q iq (Nat.lt_of_lt_of_le ql lm)⟩
  obtain ⟨m,im,ml,dest,low⟩ := shared
  have atSource : ServiceTrace.During (StackStep P r top) i m :=
    fun q iq qm => kept q iq (Nat.lt_of_lt_of_le qm ml)
  exact .inr ⟨m,im,Nat.le_trans ml lt,fun q iq qm => (atSource q iq qm).1,dest,low,
    fun q iq qm => (atSource q iq qm).2 q (Nat.le_refl _) (Nat.lt_succ_self _)⟩

theorem helperCleanStackDepthThrough (advance : ServiceTrace.AdvanceThrough) (quiet : CertQuiet)
    (p : Horizon r k t) (view : ViewAt r k t) (forms : ExecutesForms r t)
    (walk : CleanProtectedWalk s u) (stable : StableWalk top s u) (depth : DepthWalk limit s u)
    (away : s.RIP ≠ pcAt ServiceSite.post) (ki : k ≤ i) (it : i ≤ t) (b : Boundary r i s)
    (endTls : ∀ {j}, Boundary r (j+1) u → TlsEntrySp.Observation r j) :
    ServiceTrace.Through (HelperStep r k t) (HelperCut r) i t fun l =>
      Boundary r l u ∧ CleanLow r i l ∧
      ServiceTrace.During (fun q => serviceUser r q = true →
        (stackPtr (slotCpu r q)).toNat ≤ limit) i l ∧ LibFoot.Above r i l top := by
  have steps := helperCleanStackSteps advance quiet p view forms walk stable away ki it b endTls
  have src := depthSegment advance p view forms (CleanProtectedWalk.forget walk).walk depth ki it b
  rcases retainDepth steps src with ⟨part,stop⟩ | ⟨l,il,lt,part,back,low,above⟩
  · exact .inl ⟨fun j lo hi => (part j lo hi).1,stop⟩
  · refine .inr ⟨l,il,lt,fun j lo hi => (part j lo hi).1,back,?_,low,above⟩
    intro j lo hi user
    have edge := part j lo hi
    exact ⟨edge.1.below user,edge.2 user⟩

end Harness.Proofs.ProcessScrub
