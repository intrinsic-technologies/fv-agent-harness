import Harness.Proofs.ProcessSlotTransport
import X86Proofs.Step.FixedPart

set_option autoImplicit false

namespace Harness.Proofs.ProcessSlotTransport
open X86 X86.Machine X86Proofs
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.Execution
open Kernel.Spec.Guarantees.ProcessView (User UserStep)

variable {e : PlatformEnv} {sig : SignalSchedule} {b : PlatformState} {j : Nat} {p : Fin 16}

theorem next_of_bus {u : X86.State Uart.Bus}
    (step : UserStep e sig (traceWith e sig b) p j)
    (bus : letI : Bindings :=
        mkStepBindings e.staticBindings (raiseSignal (sig j) (traceWith e sig b j)).tsc
      Uart.instruction (raiseSignal (sig j) (traceWith e sig b j)).cpu
        (e.uartStatus (raiseSignal (sig j) (traceWith e sig b j)).stepNum) = some (.next u)) :
    ({u with external := (traceWith e sig b (j+1)).cpu.external} : X86.State Ram) =
      (traceWith e sig b (j+1)).cpu ∧
    ∀ q, (c6iMetalLayout.slotRange p).contains q →
      PhysicalMemory.read (traceWith e sig b (j+1)).cpu.external q =
        PhysicalMemory.read u.external.ram q := by
  obtain ⟨cpu,hstep,eq,bytes⟩ := step
  have hc : cpu = {u with external := u.external.ram} := by
    unfold cpuStep Uart.runCpu at hstep
    simp only [bus, Prod.mk.injEq, Option.some.injEq, StepResult.next.injEq] at hstep
    exact hstep.1.symm
  subst hc
  exact ⟨eq,bytes⟩

theorem user_of_fixed {u v : X86.State Uart.Bus} {c d : X86.State Ram}
    (hc : ({u with external := c.external} : X86.State Ram) = c)
    (hd : ({v with external := d.external} : X86.State Ram) = d)
    (fixed : fixedPart v = fixedPart u) :
    d.CPL = c.CPL ∧ d.CR3 = c.CR3 := by
  rw [← hc,← hd]
  exact ⟨congrArg (·.CPL) fixed,congrArg (·.CR3) fixed⟩

end Harness.Proofs.ProcessSlotTransport
