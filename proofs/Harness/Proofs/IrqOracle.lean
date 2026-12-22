import Harness.Proofs.IrqOracleDecode
import Harness.Proofs.IrqSimulation

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 16384
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.Low

open X86 X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Execution Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Kernel.Spec.Statement Kernel.Spec.World Harness.Spec.Runtime X86Proofs
open Device
open scoped X86.Machine.Hardware

namespace IrqOracle

theorem step {L : LayoutConfig} {sb : StaticPlatformBindings} (tsc : BitVec 64)
    (valid : IrqBindings L sb) {s t : ICpu} (v : History) (same : SameBits s.oracle v.oracle)
    (run : letI := mkStepBindings sb tsc
      X86.Machine.step s = some (.next t)) :
    letI := mkStepBindings sb tsc
    ∃ w, X86.Machine.step (putHistory v s) = some (.next (putHistory w t)) ∧
      Progress (history s) v (history t) w := by
  letI := mkStepBindings sb tsc
  change X86.Machine.step s = some (.next t) at run
  change ∃ w, X86.Machine.step (putHistory v s) = some (.next (putHistory w t)) ∧ _
  unfold X86.Machine.step at run ⊢
  obtain ⟨⟨r,u⟩, action, eq⟩ := Option.map_eq_some_iff.mp run
  have stable : PartialStable X86.Helpers.Step := Checked.X86.Helpers.Step L sb tsc valid
  obtain ⟨w,run',bits⟩ := stable s v same r u action
  cases r with
  | ok =>
    cases eq
    exact ⟨w,Option.map_eq_some_iff.mpr ⟨(_, _),run',rfl⟩,bits⟩
  | error err => cases err <;> cases eq

def record (a : RamState) : History := ⟨a.oracle,a.traceEventsRev⟩

def ramHistory (v : History) (a : RamState) : RamState :=
  {a with oracle := v.oracle, traceEventsRev := v.events}

def platformHistory (v : History) (s : PlatformState) : PlatformState :=
  {s with cpu := ramHistory v s.cpu}

variable {L : LayoutConfig} {e : PlatformEnv} {s : PlatformState}

theorem processorHistory (ok : EnvValid L e) (v : History) (same : SameBits s.cpu.oracle v.oracle)
    {a : RamState} {log : List Uart.Write} (run : processor e s = (some (.next a),log)) :
    ∃ w, processor e (platformHistory v s) = (some (.next (ramHistory w a)),log) ∧
      Progress (record s.cpu) v (record a) w := by
  letI := mkStepBindings e.staticBindings s.tsc
  unfold processor cpuStep Uart.runCpu at run ⊢
  cases h : Uart.instruction s.cpu (e.uartStatus s.stepNum) with
  | none => rw [h] at run; cases run
  | some out =>
    rw [h] at run
    cases out with
    | failed _ _ | ended _ _ => cases run
    | next u =>
      cases run
      obtain ⟨w,x,bits⟩ := step (s := {s.cpu with external :=
          {ram := s.cpu.external, status := e.uartStatus s.stepNum}})
        (t := u) (L := L) (sb := e.staticBindings) s.tsc ⟨ok.1,ok.2.2.1⟩ v same h
      have hm : Uart.instruction (platformHistory v s).cpu
          (e.uartStatus (platformHistory v s).stepNum) = some (.next (putHistory w u)) := x
      refine ⟨w,?_,bits⟩
      erw [hm]
      rfl

theorem stoppedHistory (ok : EnvValid L e) (v : History) (same : SameBits s.cpu.oracle v.oracle)
    (stopped : memory e s = none) : memory e (platformHistory v s) = none := by
  unfold memory at stopped ⊢
  cases eq : processor e (platformHistory v s) with
  | mk res log =>
    cases res with
    | none => rfl
    | some res =>
      cases res with
      | failed _ _ | ended _ _ => rfl
      | next a =>
        obtain ⟨w,x,_⟩ := processorHistory ok (s := platformHistory v s)
          ⟨s.cpu.oracle,s.cpu.traceEventsRev⟩ same.symm eq
        change processor e s = (some (.next (ramHistory w a)),log) at x
        rw [x] at stopped
        contradiction

end IrqOracle

open IrqOracle

theorem Irq.CpuAgreement.history {L : LayoutConfig} {e : PlatformEnv}
    (ok : EnvValid L e) (s : PlatformState) (events : List (String × String))
    (o : X86.Runtime.Oracle) (same : SameBits s.cpu.oracle o) :
    Irq.CpuAgreement e s {s with cpu := {s.cpu with traceEventsRev := events, oracle := o}} := by
  refine ⟨?_,stoppedHistory ok ⟨o,events⟩ same⟩
  intro a log run
  obtain ⟨w,x,_⟩ := processorHistory ok ⟨o,events⟩ same run
  refine ⟨_,x,?_,fun _ _ => rfl⟩
  simp only [ramHistory,ResumesAs,VectorFpRegsEq,SystemRegistersEq,and_self]

end JobChannel.HTTPS.Agent.Low
