import Harness.Proofs.IrqCoreDeferred
import Harness.Proofs.IrqCoreMemory
import Harness.Proofs.IrqConstruct

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 16384
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.Low
open X86 X86.Machine X86.Helpers X86.Runtime X86Proofs
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Harness.Spec.Runtime Kernel.Spec.Guarantees
open Kernel.Spec.Statement Kernel.Spec.Guarantees.Definitions Kernel.Spec.Execution Device
open scoped X86.Machine.Hardware
variable {L : LayoutConfig} {e : PlatformEnv} {s t u : PlatformState}

namespace IrqTransport

abbrev Event := Asynchronous_Event_Type × Int

def pendingCpu (v : Event) (a : RamState) :=
  {a with Current_Event := v.1, Interrupt_Vector := v.2}

def pending (v : Event) (s : PlatformState) := {s with cpu := pendingCpu v s.cpu}

def bus (e : PlatformEnv) (s : PlatformState) : Cpu :=
  {s.cpu with external := {ram := s.cpu.external, status := e.uartStatus s.stepNum}}

def Deferred (e : PlatformEnv) (s : PlatformState) : Prop :=
  letI := mkStepBindings e.staticBindings s.tsc
  Handle_Asynchronous_Event.run (resetStepFields (bus e s)) =
    (.ok false,clearSti (resetStepFields (bus e s)))

theorem deferred_none (h : s.cpu.Current_Event = .No_Event) : Deferred e s := by
  letI := mkStepBindings e.staticBindings s.tsc
  exact handleAsynchronousEvent_run_noEvent _ h

theorem deferred_irq (h : s.cpu.Current_Event = .Interrupt_Event)
    (mask : interruptFlag s.cpu = 0#1) : Deferred e s := by
  letI := mkStepBindings e.staticBindings s.tsc
  exact handleAsynchronousEvent_run_interruptMasked _ h mask

theorem step_pending {sb : StaticPlatformBindings} (tsc : Word)
    (ok : IrqBindings L sb) {a b : ICpu} (v : Event)
    (src : letI := mkStepBindings sb tsc
      Handle_Asynchronous_Event.run (resetStepFields a) = (.ok false,clearSti (resetStepFields a)))
    (dst : letI := mkStepBindings sb tsc
      Handle_Asynchronous_Event.run (resetStepFields (putEvent v a)) =
        (.ok false,clearSti (resetStepFields (putEvent v a))))
    (step : letI := mkStepBindings sb tsc
      X86.Machine.step a = some (.next b)) :
    letI := mkStepBindings sb tsc
    X86.Machine.step (putEvent v a) = some (.next (putEvent v b)) := by
  letI := mkStepBindings sb tsc
  change X86.Machine.step a = some (.next b) at step
  change X86.Machine.step (putEvent v a) = _
  unfold X86.Machine.step at step ⊢
  obtain ⟨⟨r,u⟩,run,eq⟩ := Option.map_eq_some_iff.mp step
  have stable : PartialStable ordinaryAction :=
    Checked.JobChannel.HTTPS.Agent.Low.IrqTransport.ordinaryAction L sb tsc ok
  rw [step_eq_ordinary _ src] at run
  rw [step_eq_ordinary _ dst]
  refine Option.map_eq_some_iff.mpr ⟨(r,putEvent v u),stable a (v,none) r u run,?_⟩
  cases r with
  | ok => cases eq; rfl
  | error err => cases err <;> cases eq

theorem processor_pending {a : RamState} {log : List Uart.Write}
    (ok : EnvValid L e) (v : Event) (src : Deferred e s) (dst : Deferred e (pending v s))
    (step : processor e s = (some (.next a),log)) :
    processor e (pending v s) = (some (.next (pendingCpu v a)),log) := by
  letI := mkStepBindings e.staticBindings s.tsc
  unfold processor cpuStep Uart.runCpu at step ⊢
  cases h : Uart.instruction s.cpu (e.uartStatus s.stepNum) with
  | none => rw [h] at step; cases step
  | some out =>
    rw [h] at step
    cases out with
    | failed _ _ | ended _ _ => cases step
    | next u =>
      cases step
      have extended : Uart.instruction (pending v s).cpu
          (e.uartStatus (pending v s).stepNum) = some (.next (putEvent v u)) :=
        step_pending (a := bus e s) (L := L) (sb := e.staticBindings) s.tsc
          ⟨ok.1,ok.2.2.1⟩ v src dst h
      erw [extended]
      rfl

end IrqTransport

namespace Irq.CpuAgreement
open IrqTransport

theorem pending (ok : EnvValid L e) (v : IrqTransport.Event) (src : Deferred e s)
    (dst : Deferred e (IrqTransport.pending v s)) : CpuAgreement e s (IrqTransport.pending v s) := by
  constructor
  · intro a log step
    refine ⟨_,processor_pending ok v src dst step,?_,fun _ _ => rfl⟩
    simp only [pendingCpu,ResumesAs,VectorFpRegsEq,SystemRegistersEq,and_self]
  · intro stop
    unfold memory at stop ⊢
    cases h : processor e (IrqTransport.pending v s) with
    | mk result log =>
      cases result with
      | none => rfl
      | some out =>
        cases out with
        | ended _ _ | failed _ _ => rfl
        | next a =>
          have rev : processor e s = (some (.next
              (pendingCpu (s.cpu.Current_Event,s.cpu.Interrupt_Vector) a)),log) :=
            processor_pending (s := IrqTransport.pending v s) (a := a) (log := log) ok (s.cpu.Current_Event,s.cpu.Interrupt_Vector) dst src h
          rw [rev] at stop
          contradiction

end Irq.CpuAgreement
end JobChannel.HTTPS.Agent.Low
