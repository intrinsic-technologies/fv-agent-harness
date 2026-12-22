import Harness.Proofs.ProcessTransportCursorJournalCut

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView Kernel.Spec.PacketFilter
open Kernel.Spec.PageTable
open _root_.Harness.Spec.Headline _root_.Harness.Proofs.Headline.Transport
open _root_.Harness.Proofs.KernelSupport.LifterPaging (mapped_read)
open _root_.Harness.Proofs.ServiceObservable (JournalQuiet arrival_iff serviceUser_iff)
open _root_.Harness.Spec.Runtime (large)
open JobChannel.Startup JobChannel.Gate JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

attribute [local irreducible] _root_.Harness.Spec.Runtime.Run.state

variable {start k n m t j l : Nat} {r : KernelRun} {s u : Slot.CPU} {cfg : FilterConfig} {z : Socket}

theorem JournalLinked.backed (link : JournalLinked start r k n t cfg z s)
    (view : ViewAt r k t) : Slot.Backed s.external.ram := by
  have bound := link.bound
  have live := view.backed 0 (k+n) (by omega) (by omega) link.user
  intro x valid
  have h := link.agree.bytes x.toNat valid
  rw [BitVec.ofNat_toNat,BitVec.setWidth_eq] at h
  have addr : (Window.view Slot.home Slot.pages).vaToPa x = some (Slot.phys x) :=
    Window.translates.mpr ⟨valid,rfl⟩
  have same := (mapped_read s.external addr).symm.trans h
  have ok := live _ (userByteAddress_in_slot (link.mapped _ valid))
  exact (congrArg Option.isSome same).trans ok

theorem journalQuietAway (h : JournalQuiet r start j) (gap : Away r.state 0 j l)
    (off : ¬ User r.state (j+1) 0) : JournalQuiet r start l := by
  intro d lo hi
  rcases Nat.lt_or_ge d j with early | late
  · exact h d lo early
  have absent : ∀ a, serviceArrival r d a = false := by
    intro a
    apply Bool.eq_false_iff.mpr
    intro hit
    obtain ⟨pre,post,_⟩ := arrival_iff.mp hit
    rcases Nat.eq_or_lt_of_le late with rfl | after
    · exact off (serviceUser_iff.mp post)
    · exact gap d after hi (serviceUser_iff.mp pre)
  exact ⟨absent _,absent _,absent _,absent _⟩

theorem JournalCut.gap (h : JournalCut r start j) (gap : Away r.state 0 j l)
    (off : ¬ User r.state (j+1) 0)
    (allowed : Call large r.state 0 j → nr r.state j ∈ [32,33,34,35]) :
    JournalCut r start l := by
  exact ⟨journalQuietAway h.1 gap off,h.2.away gap allowed⟩

theorem JournalCut.advance (h : JournalCut r start j)
    (dest : Boundary r (j+1) u) (last : JournalTarget u.RIP) :
    JournalCut r start (j+1) := by
  refine ⟨?_,h.2.ordinary dest.user⟩
  intro d lo hi
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with early | same
  · exact h.1 d lo early
  subst d
  have absent : ∀ a, u.RIP ≠ pcAt a → serviceArrival r j a = false := by
    intro a miss
    exact Bool.eq_false_iff.mpr fun hit =>
      miss (dest.agree.regs.rip.trans (arrival_iff.mp hit).2.2)
  exact ⟨absent _ last.1,absent _ last.2.1,absent _ last.2.2.1,absent _ last.2.2.2⟩

theorem JournalLinked.cut (h : JournalLinked start r k n t cfg z s) :
    JournalCut r start (k+n) := ⟨h.quiet,h.calls⟩

theorem JournalLinked.advance (h : JournalLinked start r k n t cfg z s)
    (lt : k+n < t) (dest : Boundary r (k+n+1) u) (last : JournalTarget u.RIP) :
    JournalLinked start r k (n+1) t cfg z u :=
  let done := JournalCut.advance h.cut dest last
  ⟨dest,h.reach,lt,done.1,done.2⟩

theorem JournalLinked.retryProtected (h : JournalLinked start r k n t cfg z s) (_p : Horizon r k t)
    {P : Nat → Prop}
    (classify : ∀ j, k+n ≤ j → j < t → Boundary r j s → P j ∨ Interrupted r j t) :
    JournalCut r start t ∨ ∃ m, n ≤ m ∧ k+m < t ∧ JournalLinked start r k m t cfg z s ∧
      P (k+m) ∧ (CallbackSite s.RIP → NoSend r (k+n) (k+m)) := by
  suffices go : ∀ fuel m : Nat, n ≤ m → t ≤ k+m+fuel → JournalLinked start r k m t cfg z s →
      (CallbackSite s.RIP → NoSend r (k+n) (k+m)) → JournalCut r start t ∨
      ∃ l, n ≤ l ∧ k+l < t ∧ JournalLinked start r k l t cfg z s ∧
        P (k+l) ∧ (CallbackSite s.RIP → NoSend r (k+n) (k+l)) from
    go t n (Nat.le_refl _) (by omega) h (fun _ => .empty)
  intro fuel
  induction fuel with
  | zero =>
    intro m lo bound link _
    exact .inl (link.finishCut (by have := link.bound; omega))
  | succ fuel ih =>
    intro m lo bound link quiet
    by_cases lt : k+m < t
    · rcases classify (k+m) (by omega) lt link.toBoundary with
        hit | ⟨miss,⟨gap,off⟩ | ⟨le,i⟩⟩
      · exact .inr ⟨m,lo,lt,link,hit,quiet⟩
      · exact .inl (JournalCut.gap link.cut gap off fun call => (miss call).elim)
      · have q := JournalCut.gap link.cut i.next.away
          (i.next.away (k+m+1) (by omega) (by omega)) fun call => (miss call).elim
        have next : JournalLinked start r k (m+2) t cfg z s :=
          ⟨link.toBoundary.interrupt i.next i.regs i.flags i.mem i.clear,link.reach,le,q.1,q.2⟩
        exact ih (m+2) (by omega) (by omega) next (fun site =>
          (quiet site).join (.delayed i.next.away (by omega) (link.agree.regs.rip ▸ site)))
    · exact .inl (link.finishCut (by have := link.bound; omega))

theorem JournalLinked.retryQuiet (h : JournalLinked start r k n t cfg z s) (p : Horizon r k t)
    {P : Nat → Prop}
    (classify : ∀ j, k+n ≤ j → j < t → Boundary r j s → P j ∨ Interrupted r j t)
    (site : CallbackSite s.RIP) :
    JournalCut r start t ∨ ∃ m, n ≤ m ∧ k+m < t ∧ JournalLinked start r k m t cfg z s ∧
      P (k+m) ∧ NoSend r (k+n) (k+m) := by
  rcases h.retryProtected p classify with done | ⟨m,le,lt,link,hit,quiet⟩
  · exact .inl done
  · exact .inr ⟨m,le,lt,link,hit,quiet site⟩

variable [zone : SiteScope]

theorem JournalLinked.stepLast (h : JournalLinked start r k n t cfg z s) (p : Horizon r k t)
    (run : Simulates r k t) (edge : CertStep s u) (last : JournalTarget u.RIP) :
    JournalCut r start t ∨ ∃ m, n < m ∧ JournalLinked start r k m t cfg z u ∧
      NoSend r (k+n) (k+m) ∧ serviceUser r (k+m-1) = true := by
  rcases h.retryQuiet p (P := fun j => Boundary r (j+1) u)
    (fun j lo => run edge j (by omega)) edge.region with done | ⟨m,le,lt,link,dest,quiet⟩
  · exact .inl done
  · refine .inr ⟨m+1,by omega,link.advance lt dest last,quiet.join (.step edge link.toBoundary dest),?_⟩
    rw [show k+(m+1)-1 = k+m by omega]
    exact serviceUser_iff.mpr link.user

theorem JournalLinked.stepQuiet (h : JournalLinked start r k n t cfg z s) (p : Horizon r k t)
    (run : Simulates r k t) (edge : CertStep s u) (last : JournalTarget u.RIP) :
    JournalCut r start t ∨ ∃ m, n < m ∧ JournalLinked start r k m t cfg z u ∧
      NoSend r (k+n) (k+m) := by
  rcases h.stepLast p run edge last with done | ⟨m,lt,link,quiet,_⟩
  · exact .inl done
  · exact .inr ⟨m,lt,link,quiet⟩

private theorem traceWalk (h : JournalLinked start r k n t cfg z s) (p : Horizon r k t)
    (run : Simulates r k t) (path : CertWalk s u) (last : JournalTarget u.RIP) :
    JournalCut r start t ∨ ∃ m, n ≤ m ∧ JournalLinked start r k m t cfg z u ∧
      NoSend r (k+n) (k+m) ∧ ((m = n ∧ s = u) ∨ serviceUser r (k+m-1) = true) := by
  induction path generalizing n with
  | nil => exact .inr ⟨n,Nat.le_refl _,h,.empty,.inl ⟨rfl,rfl⟩⟩
  | cons edge tail ih =>
    rcases h.stepLast p run edge (tail.source last) with done | ⟨m,lt,next,q,issued⟩
    · exact .inl done
    rcases ih next last with done | ⟨l,le,after,rest,stop⟩
    · exact .inl done
    refine .inr ⟨l,by omega,after,q.join rest,.inr ?_⟩
    rcases stop with ⟨rfl,_⟩ | user
    · exact issued
    · exact user

theorem JournalLinked.walkLast (h : JournalLinked start r k n t cfg z s) (p : Horizon r k t)
    (run : Simulates r k t) (path : CertWalk s u) (last : JournalTarget u.RIP) :
    JournalCut r start t ∨ ∃ m, n ≤ m ∧ JournalLinked start r k m t cfg z u ∧
      NoSend r (k+n) (k+m) ∧ (s.RIP ≠ u.RIP → serviceUser r (k+m-1) = true) := by
  rcases traceWalk h p run path last with done | ⟨m,le,next,q,stop⟩
  · exact .inl done
  refine .inr ⟨m,le,next,q,fun moved => ?_⟩
  rcases stop with ⟨_,rfl⟩ | user
  · exact (moved rfl).elim
  · exact user

theorem JournalLinked.walkQuiet (h : JournalLinked start r k n t cfg z s) (p : Horizon r k t)
    (run : Simulates r k t) (path : CertWalk s u) (last : JournalTarget u.RIP) :
    JournalCut r start t ∨ ∃ m, n ≤ m ∧ JournalLinked start r k m t cfg z u ∧
      NoSend r (k+n) (k+m) := by
  rcases h.walkLast p run path last with done | ⟨m,le,link,q,_⟩
  · exact .inl done
  · exact .inr ⟨m,le,link,q⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport
