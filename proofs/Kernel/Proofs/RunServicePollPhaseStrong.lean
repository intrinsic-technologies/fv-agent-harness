import Kernel.Proofs.RunServicePollPhase
import Kernel.Proofs.AssemblyStrongPark
import Kernel.Proofs.HighCopyIngressAfterPhase
import Kernel.Proofs.HighCopyIngressAfterPhaseGuard

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y : PlatformState} {k h : Nat} {o : StepObs}

theorem StrongParkTick.phaseRead (hw : valid w)
    (s : SlotModel.NetRun.Sampled w e sig 0x2096b2 (SlotModel.NetRun.Ready.phaseOp h) k x y o)
    (ctrl : RunControl x) (hm : restricted w x.cpu.external) :
    StrongParkTick w e sig b k x y o ∧
      (FxState.ValidMXCSR x.cpu.MXCSR → FxState.ValidMXCSR y.cpu.MXCSR) := by
  obtain ⟨tick,mx⟩ := ParkTick.phase (b := b) hw s ctrl hm (RunIngress.phaseGuard s)
  exact ⟨⟨tick,RunIngress.PairedAll.phase s⟩,mx⟩

end Kernel.Proofs.Direct.RunGuardCold
