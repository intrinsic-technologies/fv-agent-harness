import Harness.Proofs.ProcessScrubIssue
import Harness.Proofs.LibTablesGeneric
import Harness.Proofs.ServiceObservable

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option backward.isDefEq.lazyWhnfCore true
namespace Harness.Proofs.ProcessScrub
open Harness.Spec.Headline Harness.Spec.ServiceSlot Harness.Spec.ServiceSecurity
open Harness.Spec.Runtime (large)
open JobChannel.HTTPS.Agent JobChannel.HTTPS.Agent.ServiceElf
open JobChannel.HTTPS.Agent.ServiceElf.Transport
open Kernel.Spec.Guarantees.ProcessView (User Call)
open Kernel.Spec.Machine
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3
attribute [local irreducible] Harness.Spec.Runtime.Run.state

variable {r : KernelRun} {k t i j a : Nat} {s u v : Slot.CPU}

theorem Cut.quiet (h : ¬ AtCall r t) : Cut r k t := fun call => (h call).elim

theorem certLow (step : CertStep s u) : s.RIP.toNat < 0x100004c6e := by
  obtain ⟨op,ip,_,_,_,low,_⟩ := step.certified
  rw [ip]
  change (BitVec.ofNat 64 0x100000000 + BitVec.ofNat 64 op.off).toNat < 0x100004c6e
  rw [← BitVec.ofNat_add,BitVec.toNat_ofNat]
  omega

theorem Step.ordinaryOf (before : Boundary r j s) (after : Boundary r (j+1) u)
    (page : u.RIP ≠ pcAt ServiceSite.pageConsumed)
    (writes : Code.PreservesPrivate s u ∨
      ∀ a, k ≤ a → a < j → serviceArrival r a ServiceSite.pageConsumed = true →
        AccessStore r a j)
    (posts : u.RIP = pcAt ServiceSite.post → AtCall r t → Completed r j t)
    (_p : Horizon r k t) (_jt : j < t) (_low : s.RIP.toNat < 0x100004c6e)
    (_store : LibFoot.GuestStore s u) (_tls : TlsEntrySp.Observation r j)
    (_edge : ServiceStep s u) :
    Step r k t j := by
  have miss : ¬ Call large r.state 0 j := by
    intro call
    have user := after.user.1
    rw [call.2.2.1] at user
    contradiction
  refine ⟨⟨fun h => (miss h).elim,fun h => (miss h).elim,fun h => (miss h).elim,?_,
    fun hit => posts (after.rip.symm.trans (ServiceObservable.arrival_iff.mp hit).2.2)⟩,
    fun _ off _ => (off after.user).elim⟩
  intro _ _ a ka aj start
  refine ⟨Bool.eq_false_iff.mpr fun h =>
    page (after.rip.symm.trans (ServiceObservable.arrival_iff.mp h).2.2),?_⟩
  rcases writes with keep | store
  · exact .inr ⟨s,u,before.projection,after.projection,keep⟩
  · exact .inl (store a ka aj start)

theorem Step.protectedOf (before : Boundary r j s) (after : Boundary r (j+1) u)
    (target : ProtectedTarget u)
    (writes : Code.PreservesPrivate s u ∨
      ∀ a, k ≤ a → a < j → serviceArrival r a ServiceSite.pageConsumed = true →
        AccessStore r a j)
    (p : Horizon r k t) (jt : j < t) (low : s.RIP.toNat < 0x100004c6e)
    (store : LibFoot.GuestStore s u) (tls : TlsEntrySp.Observation r j)
    (edge : ServiceStep s u) :
    Regular r k t j := by
  refine ⟨Step.ordinaryOf before after target.1 writes
    (fun h => (target.2.1 h).elim) p jt low store tls edge,?_⟩
  intro hit same
  have pc := after.rip.symm.trans (ServiceObservable.arrival_iff.mp hit).2.2
  exact target.2.2 pc ((after.projection.regs 7 (by decide)).symm.trans same)

theorem serviceCallThrough (advance : ServiceTrace.AdvanceThrough) (quiet : ServiceQuiet) :
    ServiceCallThrough := by
  intro r k i t s u p view forms step target keep low ki it b endTls
  rcases advance p view forms step ki it b with
    ⟨retry,last⟩ | ⟨j,ij,_,retry,jt,before,after⟩
  · refine .inl ⟨fun l il lt => Step.retry (retry l il lt),?_⟩
    intro call
    exact quiet (last (ServiceObservable.serviceUser_iff.mp call.1)) step low call
  · refine .inr ⟨j+1,by omega,jt,?_,j,ij,rfl,before,after⟩
    intro l il lj
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ lj) with eq | lt
    · subst l
      exact Step.protectedOf before after target (.inl keep.keep) p jt low keep.store
        (endTls before after) step
    · exact Step.retry (retry l il lt)

theorem serviceThrough (advance : ServiceTrace.AdvanceThrough) (quiet : ServiceQuiet) :
    ServiceThrough := by
  intro r k i t s u p view forms step target keep low ki it b endTls
  rcases serviceCallThrough advance quiet p view forms step target keep low ki it b
      (fun _ dest => endTls dest) with cut | ⟨l,il,lt,steps,j,ij,eq,_,back⟩
  · exact .inl cut
  · exact .inr ⟨l,il,lt,steps,by omega,back⟩

private def Until (r : KernelRun) (k t : Nat) (v : Slot.CPU) (i : Nat) :=
  ServiceTrace.Through (Regular r k t) (fun j => ¬ AtCall r j) i t
    fun l => Boundary r l v

private theorem prepend (ij : i ≤ j) (priorSteps : ServiceTrace.During (Regular r k t) i j)
    (now : Regular r k t j) (rest : Until r k t v (j+1)) : Until r k t v i := by
  have extend {l} (tail : ServiceTrace.During (Regular r k t) (j+1) l) :
      ServiceTrace.During (Regular r k t) i l := by
    intro m im ml
    rcases Nat.lt_trichotomy m j with early | rfl | later
    · exact priorSteps m im early
    · exact now
    · exact tail m later ml
  rcases rest with ⟨tail,quiet⟩ | ⟨l,jl,lt,tail,back⟩
  · exact .inl ⟨extend tail,quiet⟩
  · exact .inr ⟨l,by omega,lt,extend tail,back⟩

private theorem one (advance : ServiceTrace.AdvanceThrough) (quiet : CertQuiet)
    (p : Horizon r k t) (view : ViewAt r k t) (forms : ExecutesForms r t)
    (step : CertStep s u) (ki : k ≤ i) (it : i ≤ t) (b : Boundary r i s)
    (next : ∀ j, i ≤ j → j < t → Boundary r j s → Boundary r (j+1) u →
      ServiceTrace.During (ServiceTrace.Retry r s) i j →
      Regular r k t j ∧ Until r k t v (j+1)) : Until r k t v i := by
  rcases advance p view forms step.service ki it b with ⟨retry,last⟩ |
    ⟨j,ij,_,retry,jt,before,after⟩
  · refine .inl ⟨fun l il lt => Step.retry (retry l il lt),?_⟩
    intro call
    exact quiet (last (ServiceObservable.serviceUser_iff.mp call.1)) step call
  · obtain ⟨now,rest⟩ := next j ij jt before after retry
    exact prepend ij (fun l il lj => Step.retry (retry l il lj)) now rest

theorem protectedThrough (advance : ServiceTrace.AdvanceThrough) (quiet : CertQuiet) :
    ProtectedThrough := by
  intro r k i t s u p view forms walk
  induction walk generalizing i with
  | nil =>
    intro _ it b _
    exact .inr ⟨i,Nat.le_refl _,it,fun _ lo hi => False.elim (by omega),b⟩
  | cons step keep target tail ih =>
    intro ki it b endTls
    apply one advance quiet p view forms step ki it b
    intro j ij jt before after _
    exact ⟨Step.protectedOf before after target (.inl keep.keep) p jt (certLow step)
      keep.store (TlsEntrySp.Observation.walk after tail.walk (fun dest => endTls dest)) step.service,
      ih (i := j+1) (by omega) jt after endTls⟩

theorem GuardedErase.walk (path : GuardedErase s u) : CertWalk s u := by
  induction path with
  | nil => exact .nil _
  | cons step _ _ _ ih => exact .cons step ih

private theorem accessAbove {n : Nat} (lt : n < accessSize) :
    0x100160390 ≤ (bump access n).toNat := by
  change n < 1036 at lt
  have addr : access.toNat = 0x100de79a4 := by decide
  rw [bump,BitVec.toNat_add_of_lt] <;> rw [BitVec.toNat_ofNat] <;> omega

theorem eraseThrough (advance : ServiceTrace.AdvanceThrough) (quiet : CertQuiet) :
    EraseThrough := by
  intro r k i t entry v p view forms walk ki it wipe endTls
  obtain ⟨erase,root,dst⟩ := wipe
  suffices run : ∀ {s : Slot.CPU}, GuardedErase s v →
      ∀ l, i < l → l ≤ t → Boundary r l s →
        (∀ a, k ≤ a → a < l → serviceArrival r a ServiceSite.pageConsumed = true → a < i) →
        (∀ {j}, Boundary r (j+1) v → TlsEntrySp.Observation r j) →
        Until r k t v l by
    refine run walk (i+1) (Nat.lt_succ_self _) it root ?_ endTls
    intro a _ al hit
    by_cases same : a = i
    · subst a
      have eq := (ServiceObservable.arrival_iff.mp hit).2.2.symm.trans
        (ServiceObservable.arrival_iff.mp erase).2.2
      exact False.elim ((by decide : pcAt ServiceSite.pageConsumed ≠ pcAt ServiceSite.erase) eq)
    omega
  clear endTls walk
  intro s path
  induction path with
  | nil =>
    intro l _ lt before _ _
    exact .inr ⟨l,Nat.le_refl _,lt,fun _ lo hi => False.elim (by omega),before⟩
  | @cons s u v step target effect tail ih =>
    intro l il lt b earlier lastTls
    apply one advance quiet p view forms step (by omega) lt b
    intro j lj jt before after retry
    have prior (a : Nat) (ka : k ≤ a) (aj : a < j)
        (hit : serviceArrival r a ServiceSite.pageConsumed = true) : a < i := by
      rcases Nat.lt_or_ge a l with al | la
      · exact earlier a ka al hit
      obtain ⟨left,right,_⟩ := ServiceObservable.arrival_iff.mp hit
      exact False.elim ((retry a la aj (ServiceObservable.serviceUser_iff.mp left)).2.2.1
        (ServiceObservable.serviceUser_iff.mp right))
    constructor
    · refine Step.protectedOf before after target ?_ p jt (certLow step) ?_
        (TlsEntrySp.Observation.walk after tail.walk (fun dest => lastTls dest)) step.service
      · rcases effect with keep | store
        · exact .inl keep.keep
        · exact .inr fun a ka aj hit =>
            ⟨i,prior a ka aj hit,by omega,erase,entry,s,u,root.projection,dst,
              before.projection,after.projection,store⟩
      · rcases effect with keep | ⟨n,lt,put⟩
        · exact keep.store
        · exact .above put.change (accessAbove lt)
    · refine ih (j+1) (by omega) jt after ?_ lastTls
      intro a ka aj hit
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ aj) with rfl | lt
      · exact False.elim (target.1 (after.rip.symm.trans (ServiceObservable.arrival_iff.mp hit).2.2))
      · exact prior a ka lt hit

end Harness.Proofs.ProcessScrub
