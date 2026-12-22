import Harness.Proofs.FamilyChoice
import Harness.Proofs.WitnessSession
import Harness.Proofs.WitnessIrq
import Harness.Proofs.BootInductStorageFirst

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 1900000
set_option maxRecDepth 16384

noncomputable section

namespace JobChannel.HTTPS.Agent.BootInduct

open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Harness.Spec.Runtime Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Kernel.Spec.Execution Low

variable {r : KernelRun} {k i j : Nat}

theorem reported_before_first (_kernel : Kernel)
    (uart : ∀ i, r.env.uartStatus i = 0x60) (first : FirstUser r.state k) :
    ∃ i < k, (r.obs i).uartWrites ≠ [] := by
  have written : Device.serial r k ≠ [] :=
    @Kernel.Proofs.Guarantees.readyWrites_everyDestination deploymentDestination
      r.world r.env r.signals r.initial k r.boot uart first.1
  apply Classical.byContradiction
  intro no
  apply written
  exact List.flatMap_eq_nil_iff.mpr fun i mem =>
    Classical.byContradiction (fun ne => no ⟨i,List.mem_range.mp mem,ne⟩)

theorem quiet_cut (kernel : Kernel)
    (sig : r.signals = noSignals) (c : IrqClock r 0) (i : Nat) : c.cut i = i := by
  induction i with
  | zero => exact c.first
  | succ i ih =>
    have jump : c.hit i = c.cut i := by
      have normal {a b : Nat} (h : NmiBurst r a b) : b = a := by
        cases h with
        | nil => rfl
        | cons pair _ => exact (Witness.quiet_noPair ⟨kernel⟩ sig _ pair).elim
      exact normal (c.burst i)
    rw [c.succ,jump,ih]

theorem interrupted_cut (kernel : Kernel) (sig : r.signals = Witness.signals)
    (uart : ∀ i, r.env.uartStatus i = 0x60)
    (c : IrqClock r 0) (first : FirstUser r.state k) :
    2 < k ∧ c.cut (k-2) = k ∧ (r.state k).cpu.Current_Event = .Interrupt_Event := by
  have irq := Witness.interrupted ⟨kernel⟩ sig
  obtain ⟨i,lt,printed⟩ := reported_before_first kernel uart first
  have two : 2 ≤ i := by
    rcases (show i = 0 ∨ i = 1 ∨ 2 ≤ i by omega) with rfl|rfl|le
    · exact (printed irq.first.uart).elim
    · exact (printed irq.first.retUart).elim
    · exact le
  refine ⟨by omega,?_,?_⟩
  · rw [show k-2 = k-3+1 by omega,(irq.clock c (k-3)).2]
    omega
  · apply Witness.irqPending (k := 2) (v := 0x31) kernel (FirstUser.covered first)
      (by rw [sig]; rfl) (by omega)
    intro j gt _
    rw [sig,show j = (j-3)+3 by omega]
    rfl

end JobChannel.HTTPS.Agent.BootInduct
