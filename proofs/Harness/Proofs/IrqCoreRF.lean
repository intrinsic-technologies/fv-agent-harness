import Harness.Proofs.IrqCoreFixed
import Harness.Proofs.IrqSimulation

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 16384
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.Low
open X86Proofs X86 X86.Machine X86.Helpers Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Harness.Spec.Runtime Kernel.Spec.Guarantees Kernel.Spec.Statement
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Execution
open Device
open scoped X86.Machine.Hardware

variable {σ τ : Type} {c : X86.State σ} {flags : RFLAGS_Type}
  {e : PlatformEnv} {s : PlatformState}

theorem rf_ready_external {c : X86.State σ} (ready : ReadyToStepCore (clearResumeFlag c))
    (m : τ) : ReadyToStepCore (clearResumeFlag {c with external := m}) :=
  ⟨ready.cs,ready.lma,ready.cr4,ready.debug,ready.aet,ready.event,ready.active,ready.sti,
    ready.movss,ready.singleStep,ready.taskSwitch,ready.breakpoint,ready.busLock,ready.tf,ready.rf⟩

end JobChannel.HTTPS.Agent.Low
