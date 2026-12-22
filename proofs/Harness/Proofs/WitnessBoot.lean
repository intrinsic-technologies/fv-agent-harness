import Harness.Proofs.WitnessWorld
import Harness.Proofs.Witness.WorldImage
import Harness.Proofs.WitnessBootPoll
import Harness.Proofs.IrqMaskedClock

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 16384
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.Witness

open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.Execution
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions Kernel.Spec.Statement Harness.Spec.Runtime
open Device Low

def signals : SignalSchedule
  | 0 => some .nmi
  | 2 => some (.interrupt 0x31)
  | _ => none

noncomputable def boot (kernel : Kernel) (sig : SignalSchedule) : KernelRun :=
  run kernel synthetic synthetic_valid sig

variable {r : KernelRun} {i k j : Nat}

theorem quiet_finite (h : r.signals = noSignals) : FiniteNmiBursts r :=
  ⟨0,fun _ _ => by rw [h]; exact fun e => by contradiction⟩

theorem tail (j : Nat) (pos : 0 < j) : signals j ≠ some .nmi := by
  cases j with
  | zero => omega
  | succ i =>
    cases i with
    | zero => decide
    | succ t =>
      cases t with
      | zero => decide
      | succ _ => intro bad; contradiction

theorem live_finite (h : r.signals = signals) : FiniteNmiBursts r :=
  ⟨1,fun j hj => by rw [h]; exact tail j hj⟩

private theorem clear_after (o : ScheduledKernel r)
    (none : (r.state i).cpu.Current_Event ≠ .NMI_Event)
    (quiet : ∀ t ≥ i, r.signals t ≠ some .nmi)
    (le : i ≤ j) (cov : r.Covered (j+1)) :
    (before r j).cpu.Current_Event ≠ .NMI_Event := by
  have clear : (r.state j).cpu.Current_Event ≠ .NMI_Event := by
    induction le with
    | refl => exact none
    | @step l hl ih =>
      have prev := (o.journal (k := l) (cov.mono (Nat.le_succ _))).event
      intro pending
      have incoming := prev pending
      rw [before_eq] at incoming
      rcases s : r.signals l with _|(_|_) <;> rw [s] at incoming
      · exact ih (cov.mono (Nat.le_succ _)) incoming
      · exact quiet l hl s
      · contradiction
  rw [before_eq]
  rcases s : r.signals j with _|(_|_)
  · exact clear
  · exact (quiet j le s).elim
  · intro h; contradiction

theorem quiet_noPair (o : ScheduledKernel r) (h : r.signals = noSignals) (j : Nat) :
    ¬ NmiPair r j := by
  intro pair
  have ready : (r.state 0).cpu.Current_Event ≠ .NMI_Event := by
    rcases Irq.maskedBootReady r with a|a <;> rw [a] <;> intro bad <;> contradiction
  exact clear_after o ready (fun _ _ => by rw [h]; intro bad; contradiction)
    (Nat.zero_le j) pair.first.covered ((o.journal pair.first.covered).taken pair.delivered).1

structure Interrupted (r : KernelRun) : Prop where
  first : NmiPair r 0
  unique : ∀ i, NmiPair r i → i = 0
  irq : (before r 2).cpu.Current_Event = .Interrupt_Event
  vector : (before r 2).cpu.Interrupt_Vector = 0x31
  masked : interruptFlag (before r 2).cpu = 0#1
  retired : Platform.step r.env (before r 2) = .next (r.state 3) (r.obs 2)
  pending : (r.state 3).cpu.Current_Event = .Interrupt_Event
  covered : r.Covered 3

theorem interrupted (o : ScheduledKernel r) (h : r.signals = signals) : Interrupted r := by
  obtain ⟨ring,pair⟩ := boot_interrupt o (by rw [h]; rfl)
  have covered : r.Covered 3 := covered_kernel pair.covered (pair.resume.1.trans ring)
  have event : (before r 2).cpu.Current_Event = .Interrupt_Event := by
    rw [before_eq,h]; rfl
  have mask := IrqMasked.raised_mask (o.masked pair.covered)
  refine ⟨pair,?_,event,by rw [before_eq,h]; rfl,mask,scheduled o.booted r 2 covered,?_,covered⟩
  · intro i p
    by_cases z : i = 0
    · exact z
    have endNmi := ((o.journal pair.first.covered).taken pair.delivered).2
    have none := clear_after o endNmi (fun j hj => by rw [h]; exact tail j hj)
      (by omega : 1 ≤ i) p.first.covered
    exact (none ((o.journal p.first.covered).taken p.delivered).1).elim
  · exact (IrqTransport.traceEvent (r := r) (k := 2) (IrqTransport.deferred_irq event mask)).trans event

theorem Interrupted.clock (h : Interrupted r) (c : IrqClock r 0) (i : Nat) :
    c.hit i = i+2 ∧ c.cut (i+1) = i+3 := by
  have normal (k l : Nat) (pos : 0 < k) (burst : NmiBurst r k l) : l = k := by
    cases burst with
    | nil => rfl
    | cons p _ => exact (Nat.ne_of_gt pos (h.unique k p)).elim
  have hit : c.hit i = i+2 := by
    induction i with
    | zero =>
      have b := c.burst 0
      rw [c.first] at b
      by_cases eq : c.hit 0 = 0
      · have fail := c.normal 0
        rw [eq] at fail
        exact (fail h.first.first.covered h.first.delivered).elim
      generalize c.hit 0 = j at b eq ⊢
      cases b with
      | nil => contradiction
      | cons _ rest => exact normal 2 _ (by decide) rest
    | succ i ih =>
      have cut : c.cut (i+1) = i+3 := by rw [c.succ,ih]
      rw [normal _ _ (by omega) (c.burst (i+1)),cut]
  exact ⟨hit,by rw [c.succ,hit]⟩

end JobChannel.HTTPS.Agent.Witness
