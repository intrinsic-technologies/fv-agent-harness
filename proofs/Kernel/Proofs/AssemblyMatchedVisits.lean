import Kernel.Proofs.AssemblyRxLive
import Kernel.Proofs.AssemblyQueueProjection
import Kernel.Proofs.FlowCertTransportEarlyLaunch

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NetRun.DenialVisit
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Checked.Execution
open Kernel.Proofs.Direct.Assembly Kernel.Proofs.Direct.Assembly.Slice
open BootPair (VisitAt)
open DeferredTx (Retained)
open ProcessRun (lm)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y : PlatformState} {o : StepObs} {i k d t : Nat} {poll H : Invariant}

structure MatchedStep (H : Invariant) (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (i k : Nat) (x y : PlatformState) (o : StepObs) : Prop where
  head : x.cpu.CPL = 3 → k = i
  ledger : Ledger w e sig b k → Ledger w e sig b (k+1)
  clock : ClockCut e sig b (k+1) y
  pid : PidRun (traceWith e sig b) k → PidRun (traceWith e sig b) (k+1)
  carry : Carry H w e sig b k x → Carry H w e sig b (k+1) y
  checked : Transport.denial lm pin (traceWith e sig b) k (CoveredPrefix e sig b) →
    GuardStep w e sig b k ∧ (x.cpu.CPL ≠ 3 → RunIngress.PairedWithFilter w e sig b k x y o)

theorem PhysicalStep.matched (h : PhysicalStep H w e sig b i k x y o) :
    MatchedStep H w e sig b i k x y o := by
  refine ⟨h.1.head,h.1.ledger,h.1.clock,h.1.pid,h.2,?_⟩
  intro den
  obtain ⟨either,guard⟩ := h.1.checked den
  refine ⟨guard,?_⟩
  intro priv
  rcases either with ⟨_,u,_⟩ | tick
  · exact (priv u).elim
  exact .inl tick.2

theorem MatchedTick.step (h : MatchedTick H w e sig b k x y o) :
    MatchedStep H w e sig b i k x y o :=
  ⟨fun u => by rw [h.priv] at u; contradiction,fun prev => prev.advance h.guard,
    h.clock,h.pid,h.carry,fun _ => ⟨h.guard,fun _ => h.paired⟩⟩

structure MatchedCases (poll H : Invariant) : Prop where
  initial : ∀ {w e sig b d}, Booted pin w e b → Kernel.Proofs.Checked.FirstUser (traceWith e sig b) d →
    H w e sig b d (traceWith e sig b d)
  visit : ∀ {w e sig b k}, Booted pin w e b → CoveredPrefix e sig b (k+1) →
    VisitAt w e sig b (poll w e sig b) k (traceWith e sig b k) → Ledger w e sig b k →
    ClockCut e sig b k (traceWith e sig b k) → PidCut (traceWith e sig b) k →
    Retained w (traceWith e sig b) (obsWith e sig b) k →
    ((∃ j ≤ k, (traceWith e sig b j).cpu.CPL = 3) → H w e sig b k (traceWith e sig b k)) →
    ∃ n, 0 < n ∧ Resume.PlanCost e sig (MatchedStep H w e sig b k) n k (traceWith e sig b k)
      (fun l y => VisitAt w e sig b (poll w e sig b) l y ∧ Transfer (traceWith e sig b) k l)

theorem MatchedCases.start (h : MatchedCases poll H)
    (hb : Booted pin w e b) (first : Kernel.Proofs.Checked.FirstUser (traceWith e sig b) d) :
    Carry H w e sig b d (traceWith e sig b d) :=
  ⟨.empty (by rw [(beforeFirstTx hb first).publications]; exact Nat.zero_le _),h.initial hb first⟩

theorem MatchedCases.visits (h : MatchedCases poll H)
    (hb : Booted pin w e b) (first : Kernel.Proofs.Checked.FirstUser (traceWith e sig b) d) :
    Resume.PrefixPlan e sig (fun k a c o => ∃ i, MatchedStep H w e sig b i k a c o)
      d (traceWith e sig b d) (fun t _ => ¬ CoveredPrefix e sig b (t+1)) := by
  let inv : Resume.Post := fun t x =>
    traceWith e sig b t = x ∧ Landing w e sig b poll t ∧ Carry H w e sig b t x
  refine Resume.PrefixPlan.loop inv ⟨rfl,.first hb first,h.start hb first⟩ ?_
  rintro t a ⟨eq,land,extra⟩
  subst a
  by_cases cov : CoveredPrefix e sig b (t+1)
  · obtain ⟨n,pos,plan⟩ := h.visit hb cov land.hit land.ledger land.clock
      (fun _ => land.pid) extra.1 (fun _ => extra.2)
    have path := plan.history.map (Q := fun j a c o =>
      ∃ i, MatchedStep H w e sig b i j a c o) fun _ _ _ _ _ st => ⟨t,st⟩
    apply path.toPrefix.weaken
    rintro j y ⟨span,bound,hit,move⟩
    obtain ⟨_,actual,steps⟩ := span.traced (b₀ := b) rfl (cov.mono (Nat.le_succ t))
    subst y
    have hist := land.history.advance (show t < j by omega) move
      (fun r lo hi user => (Nat.ne_of_gt lo) ((steps r (Nat.le_of_lt lo) hi).head user))
    exact .inr ⟨by omega,rfl,⟨hit,
      span.fold (fun l _ => Ledger w e sig b l) land.ledger
        (fun _ _ _ _ old _ edge => edge.ledger old),
      span.fold (ClockCut e sig b) land.clock (fun _ _ _ _ _ _ edge => edge.clock),
      span.fold (fun l _ => PidRun (traceWith e sig b) l) land.pid
        (fun _ _ _ _ old _ edge => edge.pid old),hist⟩,
      span.fold (Carry H w e sig b) extra (fun _ _ _ _ old _ edge => edge.carry old)⟩
  exact .here (.inl cov)

theorem MatchedCases.cut (h : MatchedCases poll H) (hb : Booted pin w e b)
    (cov : CoveredPrefix e sig b k)
    (seen : ∃ j ≤ k, (traceWith e sig b j).cpu.CPL = 3) :
    Carry H w e sig b k (traceWith e sig b k) := by
  obtain ⟨d,lo,first⟩ := RunIngress.firstUserUpTo _ k seen
  obtain ⟨_,path,_⟩ := (h.visits hb first).traceThrough (b₀ := b) rfl first.covered lo
    (fun _ _ lt _ gap => gap (cov.mono lt))
  exact path.fold (Carry H w e sig b) (h.start hb first)
    (fun _ _ _ _ old _ edge => edge.elim fun _ st => st.carry old)

theorem MatchedCases.next (h : MatchedCases poll H) (hb : Booted pin w e b) (cov : CoveredPrefix e sig b k)
    (user : (traceWith e sig b k).cpu.CPL = 3) (lt : t < k) (p : Landing w e sig b poll t) :
    ∃ l, t < l ∧ l ≤ k ∧ Landing w e sig b poll l := by
  have past := h.cut hb (cov.mono (Nat.le_of_lt lt))
  have held : Retained w (traceWith e sig b) (obsWith e sig b) t := by
    by_cases seen : ∃ j ≤ t, (traceWith e sig b j).cpu.CPL = 3
    · exact (past seen).1
    intro j p f lt pub _ _
    have no := quietBeforeUser hb (n := t) (fun t lo user =>
      seen ⟨t,Nat.le_of_lt lo,user⟩) lt
    rw [pub.2.2.2.2.1] at no
    contradiction
  obtain ⟨n,pos,path⟩ := h.visit hb (cov.mono lt) p.hit p.ledger p.clock
    (fun _ => p.pid) held (fun seen => (past seen).2)
  have pre := cov.mono (Nat.le_of_lt lt)
  rcases path.until (show t ≤ k+1 by omega) with ⟨l,z,span,lo,hi,hit,move⟩ | ⟨z,span⟩
  · obtain ⟨_,eq,steps⟩ := span.traced (b₀ := b) rfl pre
    subst z
    have bound : l ≤ k := Nat.le_of_not_gt fun later =>
      (Nat.ne_of_gt lt) ((steps k (Nat.le_of_lt lt) later).head user)
    have cont := p.history.advance (show t < l by omega) move
      (fun j a b u => (Nat.ne_of_gt a) ((steps j (Nat.le_of_lt a) b).head u))
    exact ⟨l,by omega,bound,hit,
      span.fold (fun j _ => Ledger w e sig b j) p.ledger
        (fun _ _ _ _ old _ st => st.ledger old),
      span.fold (ClockCut e sig b) p.clock (fun _ _ _ _ _ _ st => st.clock),
      span.fold (fun j _ => PidRun (traceWith e sig b) j) p.pid
        (fun _ _ _ _ old _ st => st.pid old),cont⟩
  obtain ⟨_,_,steps⟩ := span.traced (b₀ := b) rfl pre
  exact ((Nat.ne_of_gt lt) ((steps k (Nat.le_of_lt lt) (Nat.lt_succ_self k)).head user)).elim

theorem MatchedCases.user (h : MatchedCases poll H) (hb : Booted pin w e b)
    (cov : CoveredPrefix e sig b k) (user : (traceWith e sig b k).cpu.CPL = 3) :
    Landing w e sig b poll k := by
  obtain ⟨d,le,first⟩ := RunIngress.firstUserUpTo (traceWith e sig b) k ⟨k,Nat.le_refl _,user⟩
  suffices ∀ n t, k ≤ t+n → t ≤ k → Landing w e sig b poll t → Landing w e sig b poll k from
    this k d (by omega) le (.first hb first)
  intro n
  induction n with
  | zero =>
    intro t bound lo p
    obtain rfl : t = k := by omega
    exact p
  | succ n ih =>
    intro t bound lo p
    rcases Nat.lt_or_eq_of_le lo with lt | rfl
    · obtain ⟨l,a,b,q⟩ := h.next hb cov user lt p
      exact ih l (by omega) b q
    exact p

theorem MatchedCases.denial (h : MatchedCases poll H) (hb : Booted pin w e b) (j : Nat) :
    Transport.denial lm pin (traceWith e sig b) j (CoveredPrefix e sig b) := by
  intro v call other raw k lt cov user act same first
  have start := h.user hb (cov.mono (Nat.le_of_lt lt)) call.1
  have stop := h.user hb cov user
  exact stop.history.reply stop.pid ⟨call,other,raw⟩ lt ⟨user,act⟩
    (activeLive start.hit call.1 call.2.1) (activeLive stop.hit user act) same first

theorem MatchedCases.facts (h : MatchedCases poll H) (hb : Booted pin w e b)
    (first : Kernel.Proofs.Checked.FirstUser (traceWith e sig b) d) (lo : d ≤ k) (cov : CoveredPrefix e sig b (k+1)) :
    GuardStep w e sig b k ∧ ((traceWith e sig b k).cpu.CPL ≠ 3 →
      RunIngress.PairedWithFilter w e sig b k (traceWith e sig b k)
        (traceWith e sig b (k+1)) (obsWith e sig b k)) := by
  obtain ⟨_,_,steps⟩ := (h.visits hb first).traceThrough (b₀ := b) (k := k+1)
    rfl first.covered (by omega) (fun _ _ lt _ gap => gap (cov.mono lt))
  obtain ⟨_,_,chk⟩ := steps k lo (Nat.lt_succ_self _)
  exact chk.checked (h.denial hb k)

theorem MatchedCases.balance (h : MatchedCases poll H) (hb : Booted pin w e b)
    (first : Kernel.Proofs.Checked.FirstUser (traceWith e sig b) d) (lo : d ≤ k) (cov : CoveredPrefix e sig b k) :
    Ledger w e sig b k := by
  obtain ⟨_,path,_⟩ := (h.visits hb first).traceThrough (b₀ := b) rfl first.covered lo
    (fun _ _ lt _ gap => gap (cov.mono lt))
  have init : Landing w e sig b poll d := .first hb first
  exact path.fold (fun t _ => Ledger w e sig b t) init.ledger
    (fun _ _ _ _ old _ edge => edge.elim fun _ st => st.ledger old)

end Kernel.Proofs.Direct.NetRun.DenialVisit
