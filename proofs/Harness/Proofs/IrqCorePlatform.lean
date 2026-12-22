import Harness.Proofs.IrqCore
import Harness.Proofs.IrqCoreMasked
import Harness.Spec.Agent.Confinement

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.Low
open X86 X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Harness.Spec.Runtime Kernel.Spec.Guarantees Kernel.Spec.Statement
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Execution
open Device
open scoped X86.Machine.Hardware
variable {r : KernelRun} {k : Nat} {e : PlatformEnv} {b d : PlatformState} {obs : StepObs}

theorem maskedProcessor {L : LayoutConfig} (ok : EnvValid L e)
    (ready : NoUrgentEvent b.cpu) (mask : interruptFlag b.cpu = 0#1)
    (v : Fin 256) {t : RamState} {log : List Uart.Write}
    (step : processor e b = (some (.next t),log)) :
    processor e (raiseSignal (some (.interrupt v)) b) =
      (some (.next (raiseCpuSignal (some (.interrupt v)) t)),log) := by
  letI := mkStepBindings e.staticBindings b.tsc
  unfold processor cpuStep Uart.runCpu at step ⊢
  cases h : Uart.instruction b.cpu (e.uartStatus b.stepNum) with
  | none => rw [h] at step; cases step
  | some out =>
    rw [h] at step
    cases out with
    | failed _ _ | ended _ _ => cases step
    | next u =>
      cases step
      have hm : Uart.instruction (raiseSignal (some (.interrupt v)) b).cpu
          (e.uartStatus (raiseSignal (some (.interrupt v)) b).stepNum) =
          some (.next (IrqTransport.putEvent (.Interrupt_Event,v.val) u)) :=
        IrqTransport.stepMasked (s := {b.cpu with external :=
            {ram := b.cpu.external, status := e.uartStatus b.stepNum}})
          (L := L) (sb := e.staticBindings) b.tsc ⟨ok.1,ok.2.2.1⟩ ready mask v.val h
      erw [hm]
      rfl

theorem maskedPlatform {L : LayoutConfig} (ok : EnvValid L e)
    (ready : NoUrgentEvent b.cpu) (mask : interruptFlag b.cpu = 0#1)
    (v : Fin 256) (step : Platform.step e b = .next d obs) :
    Platform.step e (raiseSignal (some (.interrupt v)) b) =
      .next (raiseSignal (some (.interrupt v)) d) obs := by
  unfold Platform.step at step ⊢
  cases h : processor e b with
  | mk res log =>
    have next : letI := mkStepBindings e.staticBindings b.tsc
                cpuStep e b = (res,log) := h
    dsimp only at step ⊢
    rw [next] at step
    cases res with
    | none => contradiction
    | some res =>
      cases res with
      | failed _ _ => contradiction
      | ended flag _ => cases flag <;> contradiction
      | next t =>
        have irq := maskedProcessor ok ready mask v h
        unfold processor at irq
        rw [irq]
        unfold retire at step
        cases step
        rfl

theorem ScheduledKernel.maskedIrq (o : ScheduledKernel r)
    (cov : r.Covered k) (ready : NoUrgentEvent (r.state k).cpu)
    (v : Fin 256) (step : Platform.step r.env (r.state k) = .next d obs) :
    Platform.step r.env (raiseSignal (some (.interrupt v)) (r.state k)) =
      .next (raiseSignal (some (.interrupt v)) d) obs :=
  maskedPlatform r.boot.2.1 ready (o.masked cov) v step

end JobChannel.HTTPS.Agent.Low
