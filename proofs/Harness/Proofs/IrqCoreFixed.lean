import Harness.Proofs.IrqCoreNoFetch
import Harness.Proofs.IrqCorePending
import Harness.Proofs.IrqCoreGuarded
import Harness.Proofs.IrqCoreClock

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.Low
open X86Proofs X86 X86.Machine X86.Helpers Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Harness.Spec.Runtime Kernel.Spec.Guarantees Kernel.Spec.Statement
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Execution
open Device
open scoped X86.Machine.Hardware
variable {r : KernelRun} {k l : Nat}

def irqControls {σ : Type} (s : X86.State σ) : X86.State Unit :=
  {IrqAnchor.controls s with Current_Event := .No_Event, Interrupt_Vector := 0}

theorem irqControls_stage (r : KernelRun) (k : Nat) :
    irqControls (stage r k) = irqControls (r.state k).cpu := by
  unfold stage
  rw [before_eq]
  rcases r.signals k with _|(_|_) <;> rfl

theorem ScheduledKernel.rawStep (o : ScheduledKernel r) (cov : r.Covered (k+1)) :
    letI := binding r k
    ∃ t, X86.Helpers.Step.run (stage r k) = some (.ok (),t) ∧
      (r.state (k+1)).cpu = {raw t with external := (r.state (k+1)).cpu.external} := by
  letI := binding r k
  have step := Device.scheduled o.booted r k cov
  obtain ⟨t,run⟩ := (next_iff_raw r.env (before r k)).mp ⟨_,_,step⟩
  have cpu : (processor r.env (before r k)).1 = some (.next (raw t)) := by
    unfold processor cpuStep Uart.runCpu
    rw [run]
    rfl
  refine ⟨t,?_,?_⟩
  · change X86.Machine.step (stage r k) = some (.next t) at run
    unfold X86.Machine.step at run
    obtain ⟨⟨result,u⟩,h,eq⟩ := Option.map_eq_some_iff.mp run
    cases result with
    | ok => cases eq; exact h
    | error err => cases err <;> cases eq
  · unfold Platform.step at step
    unfold processor at cpu
    dsimp only at step
    rw [cpu] at step
    have result {d : PlatformState} {obs : StepObs} {rd : List PortReadEvent}
        {wr : List PortWriteEvent} {log : List Uart.Write}
        (h : Platform.retire r.env (before r k) (raw t) rd wr log = .next d obs) :
        d.cpu = {raw t with external := d.cpu.external} := by
      unfold Platform.retire at h
      cases h
      rfl
    exact result step

private theorem anchorControls {s t : Cpu} (a : IrqAnchor.Effect s t) :
    irqControls t = irqControls s :=
  congrArg (fun z : X86.State Unit => {z with Current_Event := .No_Event, Interrupt_Vector := 0}) a

theorem ScheduledKernel.deferredEffect (o : ScheduledKernel r) (cov : r.Covered (k+1))
    (poll : letI := binding r k
            Handle_Asynchronous_Event.run (resetStepFields (stage r k)) =
              (.ok false,IrqTransport.clearSti (resetStepFields (stage r k)))) :
    (r.state (k+1)).cpu.Current_Event = (stage r k).Current_Event ∧
    ((r.state (k+1)).cpu.Event_Blocked.NMI_BLOCKED = (stage r k).Event_Blocked.NMI_BLOCKED ∨
      irqControls (r.state (k+1)).cpu = irqControls (r.state k).cpu) := by
  letI := binding r k
  obtain ⟨t,run,same⟩ := o.rawStep cov
  rw [IrqTransport.step_eq_ordinary _ poll] at run
  have checked : IrqGuard.Tracks IrqTransport.ordinaryAction :=
    IrqGuard.Checked.JobChannel.HTTPS.Agent.Low.IrqTransport.ordinaryAction
      large.layout r.env.staticBindings (before r k).tsc ⟨r.boot.2.1.1,r.boot.2.1.2.2.1⟩
  have change := checked _ _ _ run
  rw [same,← irqControls_stage]
  exact ⟨change.event,change.imp (fun a => a.1) anchorControls⟩

theorem NmiPair.deliveryControls (p : NmiPair r k) (o : ScheduledKernel r) :
    (r.state (k+1)).cpu.Current_Event = .No_Event ∧
      irqControls (r.state (k+1)).cpu = irqControls (r.state k).cpu := by
  letI := binding r k
  have taken := (o.journal p.first.covered).taken p.delivered
  have nmi : (stage r k).Current_Event = .NMI_Event := taken.1
  have cases' : IrqAnchor.Polled (resetStepFields (stage r k))
      (Handle_Asynchronous_Event.run (resetStepFields (stage r k))) :=
    IrqAnchor.pollNmi (L := large.layout) (sb := r.env.staticBindings)
      (before r k).tsc ⟨r.boot.2.1.1,r.boot.2.1.2.2.1⟩ _ nmi
  rcases cases' with skipped|⟨stop,preserved⟩
  · exact (taken.2 ((o.deferredEffect p.first.covered skipped).1.trans nmi)).elim
  obtain ⟨t,run,same⟩ := o.rawStep p.first.covered
  cases poll : Handle_Asynchronous_Event.run (resetStepFields (stage r k)) with
  | mk q u =>
    rw [poll] at stop preserved
    rw [IrqAnchor.step_noFetch poll stop] at run
    have post : IrqAnchor.PartialKeeps
        (IrqAnchor.afterPoll (stage r k).Event_Blocked.MOVSS_BLOCKING q) :=
      IrqAnchor.Checked.JobChannel.HTTPS.Agent.Low.IrqAnchor.afterPoll
        large.layout r.env.staticBindings (before r k).tsc ⟨r.boot.2.1.1,r.boot.2.1.2.2.1⟩ _ _
    have h := preserved.trans (post _ _ _ run)
    rw [same,← irqControls_stage]
    exact ⟨congrArg (·.Current_Event) h, anchorControls (s := IrqAnchor.clearEvent (resetStepFields (stage r k))) h⟩

theorem NmiPair.returnControls (p : NmiPair r k) (o : ScheduledKernel r) :
    irqControls (r.state (k+2)).cpu = irqControls (r.state (k+1)).cpu := by
  letI := binding r (k+1)
  have blocked : (stage r (k+1)).Event_Blocked.NMI_BLOCKED = true := by
    unfold stage
    rw [before_eq]
    rcases r.signals (k+1) with _|(_|_) <;> exact p.delivered.2
  have mask : (stage r (k+1)).RFLAGS.extractLsb' 9 1 = 0#1 := by
    unfold stage
    rw [before_eq]
    rcases r.signals (k+1) with _|(_|_) <;> exact o.masked p.first.covered
  have poll : Handle_Asynchronous_Event.run (resetStepFields (stage r (k+1))) =
      (.ok false,IrqTransport.clearSti (resetStepFields (stage r (k+1)))) := by
    have kind : (stage r (k+1)).Current_Event = .No_Event ∨
        (stage r (k+1)).Current_Event = .Interrupt_Event ∨
        (stage r (k+1)).Current_Event = .NMI_Event := by
      unfold stage
      rw [before_eq]
      rcases r.signals (k+1) with _|(_|_)
      · exact Or.inl (p.deliveryControls o).1
      · exact Or.inr (.inr rfl)
      · exact Or.inr (.inl rfl)
    rcases kind with no|irq|nmi
    · exact IrqTransport.handleAsynchronousEvent_run_noEvent _ no
    · exact IrqTransport.handleAsynchronousEvent_run_interruptMasked _ irq mask
    · exact IrqAnchor.pollBlocked _ nmi blocked
  rcases (o.deferredEffect p.covered poll).2 with equal|changed
  · have impossible : false = true := p.clear.symm.trans (equal.trans blocked)
    contradiction
  · exact changed

theorem NmiPair.controls (p : NmiPair r k) (o : ScheduledKernel r) :
    irqControls (r.state (k+2)).cpu = irqControls (r.state k).cpu :=
  (p.returnControls o).trans (p.deliveryControls o).2

theorem NmiBurst.controls (h : NmiBurst r k l) (o : ScheduledKernel r) :
    irqControls (r.state l).cpu = irqControls (r.state k).cpu := by
  induction h with
  | nil => rfl
  | cons p _ ih => exact ih.trans (p.controls o)

end JobChannel.HTTPS.Agent.Low
