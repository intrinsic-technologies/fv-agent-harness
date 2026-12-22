import Harness.Proofs.Release.Witness
import Harness.Proofs.BootInductHardwareState
import Harness.Proofs.BootInductTraceTransport
import Harness.Proofs.WitnessSessionLanding

set_option autoImplicit false
set_option maxHeartbeats 480000
set_option maxRecDepth 4096
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.Execution
open Kernel.Spec.Elf Harness.Spec.Runtime Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open _root_.JobChannel.Harness Low Unified Disclosure BootInduct
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

namespace Witness

variable {r : KernelRun} {start k : Nat}

structure MaskedPhase (r : KernelRun) (start : Nat) : Prop where
  ready : (r.state start).cpu.Current_Event ≠ .NMI_Event
  signals : ∀ i ≥ start, r.signals i ≠ some .nmi
  beyond : ∀ i ≥ start, ¬ r.Covered i → r.signals i = none

theorem Interrupted.phase (irq : Interrupted r) (kernel : Kernel)
    (sig : r.signals = signals) : MaskedPhase r 2 := by
  have seed : (r.state 1).cpu.Current_Event ≠ .NMI_Event := by
    rw [(irq.first.deliveryControls ⟨kernel⟩).1]
    intro bad
    contradiction
  have ready := Irq.ready_at_prefix (start := 1) (n := 1) (r := r) ⟨kernel⟩ seed
    (fun j _ => by rw [sig]; exact tail _ (by omega)) irq.first.covered
  refine ⟨?_,fun i hi => by rw [sig]; exact tail _ (by omega),?_⟩
  · change NoUrgentEvent (r.state 2).cpu at ready
    rcases ready with a|a <;> intro bad <;> rw [a] at bad <;> cases bad
  · intro i _ gap
    have high : 3 < i := Nat.lt_of_not_ge fun lo => gap (irq.covered.mono lo)
    rw [sig,show i = i-3+3 by omega]
    rfl

namespace MaskedPhase

variable (h : MaskedPhase r start) (o : ScheduledKernel r)

theorem finite (h : MaskedPhase r start) : FiniteNmiBursts r := ⟨start,h.signals⟩

noncomputable def view (h : MaskedPhase r start) (o : ScheduledKernel r) : Irq.View :=
  Irq.ofFinite o h.finite start
    (Irq.compatible_masked_until_gap o _ h.ready h.signals h.beyond)

theorem certified (h : MaskedPhase r start) (o : ScheduledKernel r) :
    Release.PrefixView (h.view o) := by
  let c := IrqClock.ofFinite o h.finite start
  let ok := Irq.compatible_masked_until_gap o c h.ready h.signals h.beyond
  refine ⟨o, fun {n} cov => ?_⟩
  have atCut (i : Nat) (le : i ≤ n) : r.Covered (c.cut i) :=
    cov.mono ((Irq.timeline c).mono le)
  exact ⟨o, c.burst, c.succ,
    fun i le => ((Irq.timeline c).aligned o ok i (atCut i le)).regs,
    fun _ => id,
    fun i le => (Irq.timeline c).alignedAtHit i ((Irq.timeline c).aligned o ok i (atCut i le)),
    fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
    fun i lt => (Irq.timeline c).agreement ok i ((c.burst i).covered (atCut i (Nat.le_of_lt lt)))
      ((Irq.timeline c).aligned o ok i (atCut i (Nat.le_of_lt lt))),
    c.padding o⟩

theorem cuts (h : MaskedPhase r start) (o : ScheduledKernel r) (i : Nat) :
    (h.view o).cut i = start+i ∧ (h.view o).hit i = start+i := by
  let c := IrqClock.ofFinite o h.finite start
  have hit := Irq.hit_maskable_only o c h.ready h.signals
  have cut : c.cut i = start+i := by
    induction i with
    | zero => exact c.first
    | succ j ih => rw [c.succ,hit,ih,Nat.add_assoc]
  exact ⟨cut,(hit i).trans cut⟩

theorem first_trace (h : MaskedPhase r start) (o : ScheduledKernel r)
    (first : FirstUser r.state ((h.view o).cut k))
    (cov : r.Covered ((h.view o).cut k+1)) :
    Release.ErasedTrace (h.view o) k (fun j => j = k+1) := by
  have endCov : (h.view o).Covered (k+1) := by
    change r.Covered ((h.view o).cut (k+1))
    rw [(h.cuts o (k+1)).1,←Nat.add_assoc,←(h.cuts o k).1]
    exact cov
  refine erasedGap (h.certified o) (Nat.le_succ _) endCov ?_
  intro j lo hi write
  have eq : j = k := by omega
  subst j
  exact write.1 (((IrqClock.ofFinite o h.finite start).burst k).resumes.1.trans first.1)

end MaskedPhase

def ScheduleAt (sig : SignalSchedule) (start : Nat) : Prop :=
  (sig = noSignals ∧ start = 0) ∨ (sig = signals ∧ start = 2)

theorem phase_from_boot (kernel : Kernel) {sig : SignalSchedule} (s : ScheduleAt sig start) :
    let r := boot kernel sig
    Irq.HardwareInputs r start ∧ MaskedPhase r start ∧
      (∃ j > start, BootWitness r j) := by
  obtain ⟨_,quiet,⟨k,a⟩,irq,_,l,lt,b,_⟩ := Release.activeHarnessBootWitness kernel
  rcases s with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · obtain ⟨_,lo,_⟩ := a.output
    refine ⟨quiet,⟨?_,(fun _ _ eq => by cases eq),fun _ _ _ => rfl⟩,k,by omega,a⟩
    rcases Irq.maskedBootReady (boot kernel noSignals) with x|x <;>
      intro bad <;> rw [x] at bad <;> contradiction
  · exact ⟨.no_delivery (fun i hi pair => by have := irq.unique i pair; omega),
      irq.phase kernel rfl,l,lt,b⟩

end Witness

namespace Release
open Witness

theorem activeHarnessWitness_firstStep (kernel : Kernel) {sig : SignalSchedule}
    {start : Nat} (s : ScheduleAt sig start) :
    let r := Witness.boot kernel sig
    let o : ScheduledKernel r := ⟨kernel⟩
    Irq.HardwareInputs r start ∧ ∃ h : MaskedPhase r start,
      let v := h.view o
      Release.PrefixView v ∧ ∃ k > 0, BootWitness r (v.cut k) ∧
        let j := v.cut k
        (r.state j).cpu.RIP = BitVec.ofNat 64 (elfEntry r.world.elfService) →
        Irq.FetchMode (r.state j) → ReadsEntry r j →
        Retired r j ∧ ErasedTrace v k (fun i => i = k+1) ∧
        ServiceSteps r j 1 Witness.bootTask (atEntry r j).trace noTransfer ∧
        (∀ server, Authenticated (atEntry r j).trace.receipts server) ∧
        (∃ q, ∀ i ≤ j+1, Prefix (driver r q) engine () (atEntry r j) i) ∧
        ∀ q : Device.Report, q.Selected r j →
          Device.Inputs (driver r q) r j 1 noTransfer (onWire r j) ∧
          ∀ i ≤ j+1, Prefix (driver r q) engine () (atEntry r j) i := by
  intro r o
  obtain ⟨hw,h,j,late,boot⟩ := phase_from_boot kernel s
  let v := h.view o
  let k := j-start
  have cut : v.cut k = j := (h.cuts o k).1.trans (Nat.add_sub_of_le (Nat.le_of_lt late))
  have seen : BootWitness r (v.cut k) := cut.symm ▸ boot
  refine ⟨hw,h,h.certified o,k,by unfold k; omega,seen,?_⟩
  intro t pc mode reads
  have schedule : sig = noSignals ∨ sig = Witness.signals :=
    s.imp (fun left => left.1) (fun right => right.1)
  have retired := service_retirement kernel sig schedule t seen.entered.first pc mode reads
  have trace := h.first_trace o seen.entered.first retired.covered
  obtain ⟨_,_,steps,auth,_,pre⟩ := first_user_prefix kernel seen.entered.first retired.covered
  exact ⟨retired,trace,steps,auth,pre,fun _ => reported_prefix kernel seen.entered.first retired.covered⟩

end Release
end JobChannel.HTTPS.Agent
