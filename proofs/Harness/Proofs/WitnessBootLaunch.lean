import Harness.Proofs.WitnessSession
import Harness.Proofs.BootInductStorageFirst
import Harness.Proofs.IrqPhysicalDispatch

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 16384
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.Witness

open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.Execution
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions Kernel.Spec.Statement Harness.Spec.Runtime
open Low

variable {r : KernelRun} {k : Nat} {out : NicResult}

theorem arrivals (kernel : Kernel) :
    let a := boot kernel noSignals
    let b := boot kernel signals
    NoNmiFlood a ∧ Irq.HardwareInputs a 0 ∧ (∃ k, BootInduct.Launch a k (BootInduct.outcome a k)) ∧
    NoNmiFlood b ∧ Interrupted b ∧ Irq.HardwareInputs b 1 ∧
      (∃ l, BootInduct.Launch b l (BootInduct.outcome b l)) := by
  intro a b
  have qa : FiniteNmiBursts a := quiet_finite rfl
  have lb : FiniteNmiBursts b := live_finite rfl
  have irq : Interrupted b := interrupted ⟨kernel⟩ rfl
  refine ⟨qa.noFlood ⟨kernel⟩,.no_delivery (fun j _ => quiet_noPair ⟨kernel⟩ rfl j),
    BootInduct.launch_fromBoot kernel qa, lb.noFlood ⟨kernel⟩,irq,?_,
    BootInduct.launch_fromBoot kernel lb⟩
  exact .no_delivery fun j pos pair => Nat.ne_of_gt pos (irq.unique j pair)

end JobChannel.HTTPS.Agent.Witness
