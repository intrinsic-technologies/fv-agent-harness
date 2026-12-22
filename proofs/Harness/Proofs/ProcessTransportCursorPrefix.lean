import Harness.Proofs.ProcessTransportCursorBoundary

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport

open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView Kernel.Spec.PacketFilter
open _root_.Harness.Spec.Headline _root_.Harness.Proofs.Headline.Transport
open _root_.Harness.Proofs.ProcessSlotTransport (ExecClear)
open X86 X86.Machine X86Proofs
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

attribute [local irreducible] _root_.Harness.Spec.Runtime.Run.state

variable {r : KernelRun} {j k n t : Nat} {s u : Slot.CPU} {cfg : FilterConfig} {z : Socket}

structure ThroughInterrupt (r : KernelRun) (j : Nat) : Prop where
  next : Next r.state 0 j (j+2)
  regs : ResumesAs (r.state j).cpu (r.state (j+2)).cpu
  flags : (r.state (j+2)).cpu.RFLAGS = expectedNmiSavedRflags (r.state j).cpu
  mem : Unchanged 0 (r.state j) (r.state (j+2))
  clear : ExecClear (r.state (j+2)).cpu

def Interrupted (r : KernelRun) (j t : Nat) : Prop :=
  ¬ Call _root_.Harness.Spec.Runtime.large r.state 0 j ∧
    ((Away r.state 0 j t ∧ ¬ User r.state (j+1) 0) ∨ (j+2 ≤ t ∧ ThroughInterrupt r j))

structure Horizon (r : KernelRun) (k t : Nat) : Prop where
  kernel : JobChannel.HTTPS.Agent.Kernel
  cov : r.Covered t
  first : k = userStart r t

theorem Horizon.frames (p : Horizon r k t) : FramesFromService r t :=
  _root_.Harness.Proofs.ProcessKernel.frames p.kernel p.cov

theorem CertStep.region [zone : SiteScope] (edge : CertStep s u) : CallbackSite s.RIP := by
  obtain ⟨_,ip,_,_,_,_,site,_⟩ := edge.checked
  rw [ip]
  exact site.region

theorem librarySite {pc : BitVec 64} (h : mbedCode pc) : CallbackSite pc := by
  simp only [mbedCode,mbedPc,Bool.and_eq_true,decide_eq_true_eq] at h
  have lo := h.1
  change 0x100004c6e ≤ pc.toNat at lo
  exact .inr (.inr (by omega))

structure NoSend (r : KernelRun) (start stop : Nat) : Prop where
  quiet : ∀ i, start ≤ i → i < stop → serviceArrival r i ServiceSite.sendBlock = false
  region : ∀ i, start ≤ i → i < stop → serviceUser r i = true → CallbackSite (r.state i).cpu.RIP

namespace NoSend
variable {b c : Nat}

instance : CoeFun (NoSend r j c) (fun _ =>
    ∀ i, j ≤ i → i < c → serviceArrival r i ServiceSite.sendBlock = false) :=
  ⟨NoSend.quiet⟩

theorem empty : NoSend r j j :=
  ⟨fun _ le lt => by omega,fun _ le lt => by omega⟩

theorem join (a : NoSend r j b) (d : NoSend r b c) : NoSend r j c := by
  constructor
  · intro i lo hi
    rcases Nat.lt_or_ge i b with before | later
    · exact a.quiet i lo before
    · exact d.quiet i later hi
  · intro i lo hi
    rcases Nat.lt_or_ge i b with before | later
    · exact a.region i lo before
    · exact d.region i later hi

theorem delayed (gap : Away r.state 0 j b) (delay : j+1 < b)
    (site : CallbackSite (r.state j).cpu.RIP) : NoSend r j b := by
  constructor
  · intro i lo hi
    apply Bool.eq_false_iff.mpr
    intro bad
    obtain ⟨pre,post,_⟩ := _root_.Harness.Proofs.ServiceObservable.arrival_iff.mp bad
    by_cases eq : i = j
    · exact gap (i+1) (by omega) (by omega)
        (_root_.Harness.Proofs.ServiceObservable.serviceUser_iff.mp post)
    · exact gap i (by omega) hi (_root_.Harness.Proofs.ServiceObservable.serviceUser_iff.mp pre)
  · intro i lo hi user
    rcases Nat.eq_or_lt_of_le lo with rfl | lt
    · exact site
    · exact False.elim (gap i lt hi
        (_root_.Harness.Proofs.ServiceObservable.serviceUser_iff.mp user))

theorem kernel (call : Call _root_.Harness.Spec.Runtime.large r.state 0 j)
    (next : Next r.state 0 j b) (site : CallbackSite (r.state j).cpu.RIP) : NoSend r j b := by
  refine delayed next.away ?_ site
  have ord := next.order
  apply Nat.lt_of_not_ge
  intro le
  have eq : b = j+1 := by omega
  have user := next.stop.1
  rw [eq,call.2.2.1] at user
  contradiction

theorem one (site : CallbackSite (r.state j).cpu.RIP)
    (miss : serviceArrival r j ServiceSite.sendBlock = false) : NoSend r j (j+1) := by
  constructor
  · intro i lo hi
    obtain rfl : i = j := by omega
    exact miss
  · intro i lo hi _
    obtain rfl : i = j := by omega
    exact site

theorem step [zone : SiteScope] (edge : CertStep s u) (src : Boundary r j s)
    (dest : Boundary r (j+1) u) : NoSend r j (j+1) :=
  one (src.agree.regs.rip ▸ edge.region)
    (Bool.eq_false_iff.mpr (fun bad => edge.noSend (dest.agree.regs.rip.trans
      (_root_.Harness.Proofs.ServiceObservable.arrival_iff.mp bad).2.2)))

end NoSend

theorem Linked.retryProtected (h : Linked r k n t cfg z s) (p : Horizon r k t)
    {P : Nat → Prop}
    (classify : ∀ j, k+n ≤ j → j < t → Boundary r j s → P j ∨ Interrupted r j t) :
    WireFromTls r t ∨
      ∃ m, n ≤ m ∧ k+m < t ∧ Linked r k m t cfg z s ∧ P (k+m) ∧ (CallbackSite s.RIP → NoSend r (k+n) (k+m)) := by
  suffices go : ∀ fuel m : Nat, n ≤ m → t ≤ k+m+fuel → Linked r k m t cfg z s →
      (CallbackSite s.RIP → NoSend r (k+n) (k+m)) → WireFromTls r t ∨ ∃ l, n ≤ l ∧ k+l < t ∧ Linked r k l t cfg z s ∧ P (k+l) ∧ (CallbackSite s.RIP → NoSend r (k+n) (k+l)) from
    go t n (Nat.le_refl _) (by omega) h (fun _ => .empty)
  intro fuel
  induction fuel with
  | zero =>
    intro m lo bound link quiet
    exact .inl (link.finish p.kernel p.cov p.first (by have := link.bound; omega))
  | succ fuel ih =>
    intro m lo bound link quiet
    by_cases lt : k+m < t
    · rcases classify (k+m) (by omega) lt link.toBoundary with hit | ⟨miss,⟨gap,_⟩ | ⟨le,i⟩⟩
      · exact .inr ⟨m,lo,lt,link,hit,quiet⟩
      · exact .inl (link.toAtCut.parked p.kernel p.cov p.first link.bound link.user gap
          (fun call => False.elim (miss call)))
      · have next := link.interrupt (m := m+2) p.frames i.next le rfl miss i.regs i.flags i.mem i.clear
        exact ih (m+2) (by omega) (by omega) next (fun site =>
          (quiet site).join (.delayed i.next.away (by omega) (link.agree.regs.rip ▸ site)))
    · exact .inl (link.finish p.kernel p.cov p.first (by have := link.bound; omega))

theorem Linked.retryQuiet (h : Linked r k n t cfg z s) (p : Horizon r k t)
    {P : Nat → Prop}
    (classify : ∀ j, k+n ≤ j → j < t → Boundary r j s → P j ∨ Interrupted r j t)
    (site : CallbackSite s.RIP) :
    WireFromTls r t ∨
      ∃ m, n ≤ m ∧ k+m < t ∧ Linked r k m t cfg z s ∧ P (k+m) ∧ NoSend r (k+n) (k+m) := by
  rcases h.retryProtected p classify with done | ⟨m,le,lt,link,hit,no⟩
  · exact .inl done
  · exact .inr ⟨m,le,lt,link,hit,no site⟩

variable [zone : SiteScope]

def Simulates (r : KernelRun) (k t : Nat) : Prop :=
  ∀ {a b : Slot.CPU}, CertStep a b → ∀ j, k ≤ j → j < t → Boundary r j a →
    Boundary r (j+1) b ∨ Interrupted r j t

theorem Linked.stepQuiet (h : Linked r k n t cfg z s) (p : Horizon r k t)
    (run : Simulates r k t) (edge : CertStep s u) :
    WireFromTls r t ∨ ∃ m, n < m ∧ Linked r k m t cfg z u ∧ NoSend r (k+n) (k+m) := by
  rcases h.retryQuiet p (P := fun j => Boundary r (j+1) u)
    (fun j lo => run edge j (by omega)) edge.region with done | ⟨m,le,lt,link,dest,quiet⟩
  · exact .inl done
  · exact .inr ⟨m+1,by omega,link.retire p.frames lt edge dest,quiet.join (.step edge link.toBoundary dest)⟩

theorem Linked.walkQuiet (h : Linked r k n t cfg z s) (p : Horizon r k t)
    (run : Simulates r k t) (walk : CertWalk s u) :
    WireFromTls r t ∨ ∃ m, n ≤ m ∧ Linked r k m t cfg z u ∧ NoSend r (k+n) (k+m) := by
  induction walk generalizing n with
  | nil => exact .inr ⟨n,Nat.le_refl _,h,.empty⟩
  | cons edge _ ih =>
    rcases h.stepQuiet p run edge with done | ⟨m,lt,next,q⟩
    · exact .inl done
    rcases ih next with done | ⟨l,le,last,rst⟩
    · exact .inl done
    · exact .inr ⟨l,by omega,last,q.join rst⟩

omit zone in
theorem Linked.retry (h : Linked r k n t cfg z s) (p : Horizon r k t)
    {P : Nat → Prop}
    (classify : ∀ j, k+n ≤ j → j < t → Boundary r j s → P j ∨ Interrupted r j t) :
    WireFromTls r t ∨
      ∃ m, n ≤ m ∧ k+m < t ∧ Linked r k m t cfg z s ∧ P (k+m) := by
  rcases h.retryProtected p classify with done | ⟨m,le,lt,link,hit,_⟩
  · exact .inl done
  · exact .inr ⟨m,le,lt,link,hit⟩

theorem Linked.walk (h : Linked r k n t cfg z s) (p : Horizon r k t)
    (run : Simulates r k t) (walk : CertWalk s u) :
    WireFromTls r t ∨ ∃ m, n ≤ m ∧ Linked r k m t cfg z u := by
  rcases h.walkQuiet p run walk with done | ⟨m,le,last,_⟩
  · exact .inl done
  · exact .inr ⟨m,le,last⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport
