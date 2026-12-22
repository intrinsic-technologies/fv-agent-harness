import Harness.Proofs.ProcessTransportColdThroughSpec
import Harness.Proofs.HighMainBootRoute
import Harness.Proofs.ProcessServiceCallsDispatch
import Harness.Proofs.ProcessTransportColdGuard
import Harness.Proofs.ProcessCut
import Harness.Proofs.ProcessTransportColdWalk
import Harness.Proofs.LibTablesGeneric

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport

open JobChannel.Startup (pcAt)
open JobChannel.Broker.Linked
open Kernel.Spec.Guarantees.ProcessView (Call Away User nr)
open _root_.Harness.Spec.Runtime (large)
open _root_.Harness.Spec.Headline
open _root_.Harness.Proofs.ServiceObservable (arrival_iff serviceUser_iff)
open _root_.Harness.Proofs.ProcessScrub (AtCall BasicStep CertQuiet Step)
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

attribute [local irreducible] _root_.Harness.Spec.Runtime.Run.state

theorem ColdTrace.beforePage (cold : ColdTrace) : ColdBefore := by
  intro r k s guest
  obtain ⟨root,main,a,b,c,d,sa,ia,ab,ib,bc,ic,cd,id,dr⟩ := cold guest
  have first := BeforePage.ofStep sa (by rw [guest.installed.start]; decide)
  have second := BeforePage.ofStep ab (by rw [ia]; decide)
  have third := BeforePage.ofStep bc (by rw [ib]; decide)
  have fourth := BeforePage.ofStep cd (by rw [ic]; decide)
  have call := BeforePage.ofStep dr (by rw [id]; decide)
  obtain ⟨ma,mb,mc,md⟩ := coldArgumentMemory guest sa ab bc cd
  have same := md.trans (mc.trans (mb.trans ma))
  have write : Binary.Change d root 0x103feffb8 0x103feffc0 :=
    (Binary.Change.still same.symm).then main.delta
  have stores : PageStores s root :=
    .cons sa (.still ma) (.cons ab (.still mb) (.cons bc (.still mc)
      (.cons cd (.still md) (.one dr (.above write (by decide))))))
  exact ⟨root,main,BeforePage.join first (BeforePage.join second (BeforePage.join third
    (BeforePage.join fourth call))),stores⟩

namespace ServiceTrace

variable {r : KernelRun} {k t i j : Nat} {s u : Slot.CPU}

private theorem startupStep (early : Earlier r k j) (noCall : ¬ Call large r.state 0 j)
    (noPost : serviceArrival r j ServiceSite.post ≠ true) : BasicStep r k t j where
  calls h := (noCall h).elim
  exited h := (noCall h).elim
  destination h := (noCall h).elim
  ordinary _ _ a lo lt hit := (early a lo lt hit).elim
  post hit := (noPost hit).elim

private theorem retryMiss {off : Nat} (retry : Retry r s j) :
    serviceArrival r j off ≠ true := by
  intro hit
  obtain ⟨pre,post,_⟩ := arrival_iff.mp hit
  exact (retry (serviceUser_iff.mp pre)).2.2.1 (serviceUser_iff.mp post)

private theorem retries (past : During (Step r k t) k i) (early : Earlier r k i)
    (retry : During (Retry r s) i j) :
    During (Step r k t) k j ∧ Earlier r k j := by
  have miss : Earlier r k j := by
    intro a lo lt
    rcases Nat.lt_or_ge a i with prev | next
    · exact early a lo prev
    · exact retryMiss (retry a next lt)
  refine ⟨?_,miss⟩
  intro a lo lt
  rcases Nat.lt_or_ge a i with prev | next
  · exact past a lo prev
  · have gap := retry a next lt
    have noCall : ¬ Call large r.state 0 a := fun h => (gap ⟨h.1,h.2.1⟩).2.1 h
    exact ⟨startupStep (fun b kb ba => miss b kb (Nat.lt_trans ba lt)) noCall (retryMiss gap),
      fun user _ _ => .inl ⟨s,(gap user).1,(gap user).2.2.2⟩⟩

private theorem targets (walk : BeforePage s u)
    (finish : u.RIP = pcAt 0x49b8 ∨ u.RIP = pcAt 0x198d) :
    s.RIP ≠ pcAt 0x1a82 ∧ (s.RIP = pcAt 0x49b8 → s = u) := by
  change CertWalk (zone := SiteScope.beforePage) s u at walk
  cases walk with
  | nil => exact ⟨by rcases finish with eq | eq <;> rw [eq] <;> decide,fun _ => rfl⟩
  | cons edge _ =>
    refine ⟨?_,fun eq => (BeforePage.miss edge eq).elim⟩
    obtain ⟨op,ip,_,_,_,low,site,_⟩ := (BeforePage.step edge).checked
    intro eq
    have addr : (pcAt op.off).toNat = 0x100000000 + op.off := by
      change ((0x100000000 : BitVec 64) + BitVec.ofNat 64 op.off).toNat = _
      rw [BitVec.toNat_add_of_lt] <;> simp only [BitVec.toNat_ofNat,
        show (0x100000000 : BitVec 64).toNat = 0x100000000 by rfl] <;> omega
    rw [← ip,eq] at addr
    change 0x100001a82 = 0x100000000 + op.off at addr
    exact site.notPost (by omega)

private theorem walkThrough (advance : AdvanceThrough) (quiet : CertQuiet)
    (p : Horizon r k t) (view : ViewAt r k t) (forms : ExecutesForms r t)
    (walk : BeforePage s u) :
    s.RIP ≠ pcAt 0x49b8 → (u.RIP = pcAt 0x49b8 ∨ u.RIP = pcAt 0x198d) →
    ∀ i, k ≤ i → i ≤ t → Boundary r i s → During (Step r k t) k i → Earlier r k i →
      Through (Step r k t) (fun j => ¬ AtCall r j ∧ Earlier r k j) k t fun l =>
        Boundary r l u ∧ ((u.RIP = pcAt 0x49b8 ∧ Arrived r k l) ∨
          (u.RIP = pcAt 0x198d ∧ Earlier r k l)) := by
  change CertWalk (zone := SiteScope.beforePage) s u at walk
  induction walk with
  | nil =>
    intro miss here i lo hi before past early
    exact .inr ⟨i,lo,hi,past,before,.inr ⟨here.resolve_left miss,early⟩⟩
  | @cons x y z edge tail ih =>
    intro _ finish i lo hi before past early
    have cert := BeforePage.step edge
    rcases advance p view forms cert.service lo hi before with
      ⟨gap,cut⟩ | ⟨j,ij,_,gap,lt,src,dst⟩
    · obtain ⟨steps,none⟩ := retries past early gap
      exact .inl ⟨steps,(fun atCall =>
        quiet (cut (serviceUser_iff.mp atCall.1)) cert atCall),none⟩
    obtain ⟨prior,miss⟩ := retries past early gap
    obtain ⟨noPost,last⟩ := targets tail finish
    have noCall : ¬ Call large r.state 0 j := by
      intro h
      have user := dst.user.1
      rw [h.2.2.1] at user
      contradiction
    have basic : BasicStep r k t j := startupStep miss noCall
      (fun hit => noPost (dst.agree.regs.rip.trans (arrival_iff.mp hit).2.2))
    have step : Step r k t j := ⟨basic,fun _ off _ => (off dst.user).elim⟩
    have steps : During (Step r k t) k (j+1) := by
      intro a ka aj
      rcases Nat.lt_or_eq_of_le (show a ≤ j by omega) with prev | rfl
      · exact prior a ka prev
      · exact step
    by_cases here : y.RIP = pcAt 0x49b8
    · have same := last here
      exact .inr ⟨j+1,by omega,lt,steps,same ▸ dst,.inl ⟨same ▸ here,j,by omega,rfl,
        arrival_iff.mpr ⟨serviceUser_iff.mpr src.user,serviceUser_iff.mpr dst.user,
          dst.agree.regs.rip.symm.trans here⟩⟩⟩
    · refine ih here finish (j+1) (by omega) lt dst steps ?_
      intro a ka aj
      rcases Nat.lt_or_eq_of_le (show a ≤ j by omega) with prev | rfl
      · exact miss a ka prev
      · exact fun hit => here (dst.agree.regs.rip.trans (arrival_iff.mp hit).2.2)

private theorem tokenSteps {l : Nat} {a issue : Slot.CPU}
    (past : During (Step r k t) k j) (early : Earlier r k j)
    (here : Boundary r j issue) (entry : Entered r j t issue)
    (pending : Launch.Machine.Pending a issue (pcAt 0x49b8) (Slot.pageOf r k))
    (gap : Away r.state 0 j l) :
    During (Step r k t) k l ∧ Earlier r k l := by
  have number := here.number (i := 36) pending.number
  have dest : (r.state j).cpu.GPR[7] = Launch.Machine.keyAddr :=
    (here.agree.regs.gpr ⟨7,by decide⟩).symm.trans pending.buffer
  have noTarget {off m : Nat} (jm : j ≤ m) (ml : m < l) : serviceArrival r m off ≠ true := by
    intro hit
    obtain ⟨src,dst,_⟩ := arrival_iff.mp hit
    rcases Nat.eq_or_lt_of_le jm with rfl | lt
    · have user := (serviceUser_iff.mp dst).1
      rw [entry.call.2.2.1] at user
      contradiction
    · exact gap m lt ml (serviceUser_iff.mp src)
  have none : Earlier r k l := by
    intro m lo hi
    rcases Nat.lt_or_ge m j with lt | le
    · exact early m lo lt
    · exact noTarget le hi
  refine ⟨?_,none⟩
  intro m lo hi
  rcases Nat.lt_trichotomy m j with lt | rfl | gt
  · exact past m lo lt
  · refine ⟨⟨fun _ => .inr ⟨number,here.agree.regs.rip.symm.trans pending.frame.rip,dest,early⟩,
      fun _ eq => (show False by omega).elim,?_,fun _ _ b kb bj seen => (early b kb bj seen).elim,
      fun hit => (noTarget (Nat.le_refl _) hi hit).elim⟩,fun _ _ miss => (miss entry.call).elim⟩
    have num : Kernel.Spec.Machine.gpr issue 0 = 36 := pending.number
    intro _
    refine ⟨issue,here,?_,?_,?_⟩
    · exact fun bad => ((show (36 : BitVec 64) ≠ 0 by decide) (num.symm.trans bad)).elim
    · exact fun bad => ((show (36 : BitVec 64) ≠ 32 by decide) (num.symm.trans bad)).elim
    · rintro (bad | bad)
      · exact ((show (36 : BitVec 64) ≠ 33 by decide) (num.symm.trans bad)).elim
      · exact ((show (36 : BitVec 64) ≠ 35 by decide) (num.symm.trans bad)).elim
  · have absent := gap m gt hi
    have miss : ¬ Call large r.state 0 m := fun call => absent ⟨call.1,call.2.1⟩
    exact ⟨startupStep (fun b kb bm => none b kb (Nat.lt_trans bm hi)) miss
      (noTarget (Nat.le_of_lt gt) hi),fun user => (absent user).elim⟩

theorem coldThrough (advance : AdvanceThrough) (quiet : CertQuiet)
    (token : HighMain.TokenReturn) : ColdThrough := by
  intro r k t s root p view forms guest before plan
  have bound : k ≤ t := by
    rw [p.first]
    exact (_root_.Harness.Proofs.ProcessCut.start r t).1
  have start : s.RIP ≠ pcAt 0x49b8 := by rw [guest.installed.start]; decide
  have past : During (Step r k t) k k := fun _ lo hi => by omega
  have early : Earlier r k k := fun _ lo hi => by omega
  have different : pcAt 0x49b8 ≠ pcAt 0x198d := by decide
  suffices finish : ∀ {i} {x v : Slot.CPU}, k ≤ i → i ≤ t → Boundary r i x →
      During (Step r k t) k i → Earlier r k i → x.RIP ≠ pcAt 0x49b8 →
      HighMain.PageSegment x v → HighMain.LaunchComplete r k root v →
      Through (Step r k t) (fun j => ¬ AtCall r j ∧ Earlier r k j) k t
        fun l => ∃ u, HighMain.LaunchComplete r k root u ∧ Boundary r l u ∧ Arrived r k l by
    rcases plan with ⟨_,v,walk,launch⟩ | ⟨_,a,issue,walk,call,resume⟩
    · exact finish (Nat.le_refl _) bound before past early start walk launch
    rcases walkThrough advance quiet p view forms walk.1 start (.inr call.frame.rip)
        k (Nat.le_refl _) bound before past early with
        done | ⟨i,ki,it,steps,atRead,hit⟩
    · exact .inl done
    have noPage : Earlier r k i :=
      (hit.resolve_left (fun h => different (h.1.symm.trans call.frame.rip))).2
    rcases dispatch p view (p.dispatches view) (HighMain.readCode call) ki it atRead with
        ⟨gap,cut⟩ | ⟨j,ij,_,gap,jt,here,entry,result⟩
    · obtain ⟨prior,none⟩ := retries steps noPage gap
      refine .inl ⟨prior,?_,none⟩
      intro atCall
      have eq := (cut (serviceUser_iff.mp atCall.1)).projection.regs 0 (by decide)
      have num := eq.trans call.number
      have bad := atCall.2.2
      rw [num] at bad
      revert bad
      decide
    obtain ⟨prior,none⟩ := retries steps noPage gap
    rcases result with away | ⟨l,lt,ret,_⟩
    · have short : Away r.state 0 j t :=
        fun m jm mt => away m jm (by omega)
      obtain ⟨all,miss⟩ := tokenSteps prior none here entry call short
      exact .inl ⟨all,fun c => away t jt (Nat.lt_succ_self _) (serviceUser_iff.mp c.1),miss⟩
    obtain ⟨all,miss⟩ := tokenSteps prior none here entry call ret.next.away
    obtain ⟨back,boundary,reply⟩ := token p view (Nat.le_trans ki ij) lt here entry ret call
    obtain ⟨v,tail,launch⟩ := resume back reply
    exact finish (Nat.le_trans (Nat.le_trans ki ij) (Nat.le_of_lt ret.next.order)) lt
      boundary all miss (by rw [reply.rip]; decide) tail launch
  intro i x v ki it atX previous none ne walk launch
  obtain ⟨u,done,rest⟩ := launch
  have endAt := done.here.ip
  rcases walkThrough advance quiet p view forms walk.1 ne (.inl endAt) i ki it atX previous none with
      cut | ⟨l,kl,lt,steps,last,hit⟩
  · exact .inl cut
  · exact .inr ⟨l,kl,lt,steps,v,⟨u,done,rest⟩,last,
      (hit.resolve_right (fun h => different (endAt.symm.trans h.1))).2⟩

end ServiceTrace
end JobChannel.HTTPS.Agent.ServiceElf.Transport
