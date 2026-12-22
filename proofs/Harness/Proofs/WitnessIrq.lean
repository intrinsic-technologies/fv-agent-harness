import Harness.Spec.KernelCompat
import Harness.Proofs.IrqMaskedEvent

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 16384
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.Witness
open Harness.Spec.KernelCompat
open X86 X86.Machine X86.Helpers X86Proofs Kernel.Spec Kernel.Spec.Platform Harness.Spec.Runtime
open Kernel.Spec.Guarantees Kernel.Spec.Execution Device Low Low.IrqTransport
open scoped X86.Machine.Hardware

variable {r : KernelRun} {k l : Nat} {v : Fin 256}

theorem irqArrival (kernel : Kernel) (cov : r.Covered k)
    (input : r.signals k = some (.interrupt v)) :
    (before r k).cpu.Interrupt_Vector = Int.ofNat v.val ∧
    (before r k).cpu.Current_Event = .Interrupt_Event ∧
    Deferred r.env (before r k) ∧
    (r.state (k+1)).cpu.Current_Event = .Interrupt_Event := by
  have o : ScheduledKernel r := ⟨kernel⟩
  have irq : (before r k).cpu.Current_Event = .Interrupt_Event := by
    rw [before_eq,input]; rfl
  have poll : Deferred r.env (before r k) :=
    deferred_irq irq (IrqMasked.raised_mask (o.masked cov))
  exact ⟨by rw [before_eq,input]; rfl,irq,poll,(traceEvent poll).trans irq⟩

theorem irqPending (kernel : Kernel) (cov : r.Covered l)
    (input : r.signals k = some (.interrupt v)) (after : k < l)
    (quiet : ∀ i, k < i → i < l → r.signals i = none) :
    (r.state l).cpu.Current_Event = .Interrupt_Event := by
  have o : ScheduledKernel r := ⟨kernel⟩
  change k + 1 ≤ l at after
  induction after with
  | refl => exact (irqArrival kernel (cov.mono (Nat.le_succ k)) input).2.2.2
  | @step i hi ih =>
    have prior := cov.mono (Nat.le_succ i)
    have pending : (before r i).cpu.Current_Event = .Interrupt_Event := by
      rw [before_eq,quiet i hi (Nat.lt_succ_self _),raiseSignal_none]
      exact ih prior (fun j gt lt => quiet j gt (Nat.lt_succ_of_lt lt))
    exact (traceEvent (r := r) (k := i)
      (deferred_irq pending (IrqMasked.raised_mask (o.masked prior)))).trans pending

end JobChannel.HTTPS.Agent.Witness
