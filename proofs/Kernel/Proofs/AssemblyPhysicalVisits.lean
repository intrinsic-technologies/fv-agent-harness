import Kernel.Proofs.AssemblyDeferredTx
import Kernel.Proofs.AssemblyDenialVisits

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NetRun.DenialVisit
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Checked.Execution
open Kernel.Proofs.Direct.Assembly Kernel.Proofs.Direct.Assembly.Slice
open BootPair (VisitAt)
open DeferredTx (Retained)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {k d : Nat} {poll H : Invariant}

def Carry (H : Invariant) (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) : Resume.Post := fun k x =>
  Retained w (traceWith e sig b) (obsWith e sig b) k ∧ H w e sig b k x

def PhysicalStep (H : Invariant) (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (i : Nat) : Check := fun k a c o =>
  LocalStep w e sig b i k a c o ∧ (Carry H w e sig b k a → Carry H w e sig b (k+1) c)

structure PhysicalCases (poll H : Invariant) : Prop where
  initial : ∀ {w e sig b d}, Booted pin w e b → Kernel.Proofs.Checked.FirstUser (traceWith e sig b) d →
    H w e sig b d (traceWith e sig b d)
  visit : ∀ {w e sig b k}, Booted pin w e b → CoveredPrefix e sig b (k+1) →
    VisitAt w e sig b (poll w e sig b) k (traceWith e sig b k) → Ledger w e sig b k →
    ClockCut e sig b k (traceWith e sig b k) → PidCut (traceWith e sig b) k →
    Retained w (traceWith e sig b) (obsWith e sig b) k →
    ((∃ j ≤ k, (traceWith e sig b j).cpu.CPL = 3) → H w e sig b k (traceWith e sig b k)) →
    ∃ n, 0 < n ∧ Resume.PlanCost e sig (PhysicalStep H w e sig b k) n k (traceWith e sig b k)
      (fun l y => VisitAt w e sig b (poll w e sig b) l y ∧ Transfer (traceWith e sig b) k l)

theorem PhysicalCases.start (h : PhysicalCases poll H)
    (hb : Booted pin w e b) (first : Kernel.Proofs.Checked.FirstUser (traceWith e sig b) d) :
    Carry H w e sig b d (traceWith e sig b d) :=
  ⟨.empty (by rw [(beforeFirstTx hb first).publications]; exact Nat.zero_le _),h.initial hb first⟩

theorem PhysicalCases.visits (h : PhysicalCases poll H)
    (hb : Booted pin w e b) (first : Kernel.Proofs.Checked.FirstUser (traceWith e sig b) d) :
    Resume.PrefixPlan e sig (fun t a c _ => Carry H w e sig b t a → Carry H w e sig b (t+1) c)
      d (traceWith e sig b d) (fun t _ => ¬ CoveredPrefix e sig b (t+1)) := by
  let inv : Resume.Post := fun t x =>
    traceWith e sig b t = x ∧ Landing w e sig b poll t ∧ Carry H w e sig b t x
  refine Resume.PrefixPlan.loop inv ⟨rfl,.first hb first,h.start hb first⟩ ?_
  rintro t a ⟨eq,land,extra⟩
  subst a
  by_cases cov : CoveredPrefix e sig b (t+1)
  · obtain ⟨n,pos,plan⟩ := h.visit hb cov land.hit land.ledger land.clock
      (fun _ => land.pid) extra.1 (fun _ => extra.2)
    have path := plan.history.map (Q := fun j a c _ =>
      Carry H w e sig b j a → Carry H w e sig b (j+1) c) fun _ _ _ _ _ st => st.2
    apply path.toPrefix.weaken
    rintro j y ⟨span,bound,hit,move⟩
    obtain ⟨_,actual,steps⟩ := span.traced (b₀ := b) rfl (cov.mono (Nat.le_succ t))
    subst y
    have hist := land.history.advance (show t < j by omega) move
      (fun r lo hi user => (Nat.ne_of_gt lo) ((steps r (Nat.le_of_lt lo) hi).1.head user))
    exact .inr ⟨by omega,rfl,⟨hit,
      span.fold (fun l _ => Ledger w e sig b l) land.ledger
        (fun _ _ _ _ old _ edge => edge.1.ledger old),
      span.fold (ClockCut e sig b) land.clock (fun _ _ _ _ _ _ edge => edge.1.clock),
      span.fold (fun l _ => PidRun (traceWith e sig b) l) land.pid
        (fun _ _ _ _ old _ edge => edge.1.pid old),hist⟩,
      span.fold (Carry H w e sig b) extra (fun _ _ _ _ old _ edge => edge.2 old)⟩
  exact .here (.inl cov)

theorem PhysicalCases.cut (h : PhysicalCases poll H) (hb : Booted pin w e b)
    (cov : CoveredPrefix e sig b k)
    (seen : ∃ j ≤ k, (traceWith e sig b j).cpu.CPL = 3) :
    Carry H w e sig b k (traceWith e sig b k) := by
  obtain ⟨d,lo,first⟩ := RunIngress.firstUserUpTo _ k seen
  obtain ⟨_,path,_⟩ := (h.visits hb first).traceThrough (b₀ := b) rfl first.covered lo
    (fun _ _ lt _ gap => gap (cov.mono lt))
  exact path.fold (Carry H w e sig b) (h.start hb first)
    (fun _ _ _ _ old _ edge => edge old)

theorem PhysicalCases.cases (h : PhysicalCases poll H) : Cases poll := by
  constructor
  intro w e sig b k hb cov hit ledger clock pid
  have past := h.cut hb (cov.mono (Nat.le_succ k))
  have held : Retained w (traceWith e sig b) (obsWith e sig b) k := by
    by_cases seen : ∃ j ≤ k, (traceWith e sig b j).cpu.CPL = 3
    · exact (past seen).1
    intro j p f lt pub _ _
    have no := quietBeforeUser hb (n := k) (fun t lo user =>
      seen ⟨t,Nat.le_of_lt lo,user⟩) lt
    rw [pub.2.2.2.2.1] at no
    contradiction
  obtain ⟨n,pos,plan⟩ := h.visit hb cov hit ledger clock pid held (fun seen => (past seen).2)
  exact ⟨n,pos,plan.map fun _ _ _ _ _ step => step.1⟩

end Kernel.Proofs.Direct.NetRun.DenialVisit
