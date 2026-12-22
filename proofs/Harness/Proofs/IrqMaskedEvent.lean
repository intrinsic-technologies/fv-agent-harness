import Harness.Proofs.IrqPending

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 16384
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.Low
open X86 X86.Machine X86.Helpers X86Proofs
open Kernel.Spec Kernel.Spec.Statement Kernel.Spec.Layout Kernel.Spec.Platform Harness.Spec.Runtime Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Execution Device
open scoped X86.Machine.Hardware
variable {r : KernelRun} {start k j : Nat}

namespace IrqTransport
variable {L : LayoutConfig} {e : PlatformEnv} {s : PlatformState}

theorem deferred_masked (h : NoUrgentEvent s.cpu) (m : interruptFlag s.cpu = 0#1) :
    Deferred e s := h.elim deferred_none (fun irq => deferred_irq irq m)

private def finalEvent (out : StepResult Uart.Bus) : Asynchronous_Event_Type :=
  match out with
  | .next t | .ended _ t | .failed _ t => t.Current_Event

private theorem cpuEvent (ok : EnvValid L e) (poll : Deferred e s) {out : StepResult Uart.Bus}
    (h : letI := mkStepBindings e.staticBindings s.tsc
      Uart.instruction s.cpu (e.uartStatus s.stepNum) = some out) :
    finalEvent out = s.cpu.Current_Event := by
  letI := mkStepBindings e.staticBindings s.tsc
  change X86.Machine.step (bus e s) = some out at h
  unfold X86.Machine.step at h
  obtain ⟨⟨q,t⟩,run,rfl⟩ := Option.map_eq_some_iff.mp h
  rw [step_eq_ordinary _ poll] at run
  have stable : PartialStable ordinaryAction :=
    Checked.JobChannel.HTTPS.Agent.Low.IrqTransport.ordinaryAction L e.staticBindings s.tsc
      ⟨ok.1,ok.2.2.1⟩
  let v := (s.cpu.Current_Event,s.cpu.Interrupt_Vector)
  have same : ordinaryAction.run (bus e s) = some (q,putEvent v t) :=
    stable (bus e s) (v,none) q t run
  have event : t.Current_Event = s.cpu.Current_Event :=
    congrArg (fun x : ICpu => x.Current_Event) (congrArg Prod.snd (Option.some.inj (run.symm.trans same)))
  cases q with
  | ok => exact event
  | error reason => cases reason <;> exact event

private def postState (out : PlatformStepResult) : PlatformState :=
  match out with
  | .next t _ | .halted t | .failed _ t => t

theorem platformEvent (ok : EnvValid L e) (poll : Deferred e s) :
    (postState (Platform.step e s)).cpu.Current_Event = s.cpu.Current_Event := by
  letI := mkStepBindings e.staticBindings s.tsc
  unfold Platform.step cpuStep Uart.runCpu
  dsimp only
  cases h : Uart.instruction s.cpu (e.uartStatus s.stepNum) with
  | none => rfl
  | some out =>
    have ev := cpuEvent ok poll h
    cases out with
    | next _ | failed _ _ => exact ev
    | ended flag _ => cases flag <;> exact ev

theorem traceEvent (poll : Deferred r.env (before r k)) :
    (r.state (k+1)).cpu.Current_Event = (before r k).cpu.Current_Event := by
  have next : r.state (k+1) = postState (Platform.step r.env (before r k)) := by
    change (runWith r.env r.signals r.initial (k+1)).1 =
      postState (Platform.step r.env (raiseSignal (r.signals k) (runWith r.env r.signals r.initial k).1))
    rw [runWith_succ]
    dsimp only
    cases Platform.step r.env (raiseSignal (r.signals k) (runWith r.env r.signals r.initial k).1) <;> rfl
  rw [next]
  exact platformEvent r.boot.2.1 poll

end IrqTransport

namespace IrqMasked
open IrqTransport

theorem raised (ready : NoUrgentEvent (r.state k).cpu) (signal : r.signals k ≠ some .nmi) :
    NoUrgentEvent (before r k).cpu := by
  rw [before_eq]
  rcases he : r.signals k with _|(_|_)
  · exact ready
  · exact (signal he).elim
  · exact .inr rfl

theorem raised_mask (m : interruptFlag (r.state k).cpu = 0#1) :
    interruptFlag (before r k).cpu = 0#1 := by
  rw [before_eq]
  rcases r.signals k with _|(_|_) <;> exact m

theorem noBurst (o : ScheduledKernel r) (ready : NoUrgentEvent (r.state k).cpu)
    (signal : r.signals k ≠ some .nmi) (b : NmiBurst r k j) : j = k := by
  cases b with
  | nil => rfl
  | cons pair _ =>
    have ev := ((o.journal pair.first.covered).taken pair.delivered).1
    rcases raised ready signal with h|h <;> rw [h] at ev <;> contradiction

end IrqMasked
end JobChannel.HTTPS.Agent.Low
