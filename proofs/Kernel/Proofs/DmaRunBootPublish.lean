import Kernel.Proofs.NicExecFlagPlan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.DmaRun
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y : PlatformState} {k j : Nat} {r : Regs} {o : StepObs}

theorem publish_frame (out : NicExec.FlagResult w e sig 0x209407 0x209411 1 k x j y) :
    Frame (NicExec.Preserved w) x.cpu.external y.cpu.external := by
  apply out.frame.mono
  intro p hp
  refine ⟨⟨hp.1,hp.2.1⟩,?_⟩
  unfold NicExec.Preserved Window at hp
  unfold Window
  omega

end Kernel.Proofs.Direct.DmaRun
