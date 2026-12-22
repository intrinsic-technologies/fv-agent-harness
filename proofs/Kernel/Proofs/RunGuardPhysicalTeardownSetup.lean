import Kernel.Proofs.RunGuardPhysicalTeardownTrack
import Kernel.Proofs.RunServiceSlotIdle
import Kernel.Proofs.SysCallAdminAq
import Kernel.Proofs.HighCertRegistered
import Kernel.Proofs.RunServiceSwitch

namespace Kernel.Proofs.Direct.RunGuardPhysicalTeardown
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Proofs.Checked.Ena
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open EgressRun RunService
open SlotModel.NetRun
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y : PlatformState} {k j h r p : Nat} {o : StepObs}
  {f : ByteArray} {live : List RxCompletion}

theorem SetupStep.quiet (s : QuietCpu e sig k x y o) : SetupStep e sig k x y o :=
  .ofCpu s.priv s.empty s.cpu s.register

variable [Kernel.Proofs.NetworkConfig]

theorem SetupStep.aq
    (s : SlotModel.HighCert.KernelSecure DmaRun.InputByte (Admin.AqLog h) w e sig k x y o) :
    SetupStep e sig k x y o := by
  have t := s.kernel.trace
  refine ⟨s.kernel.priv.1,s.live.quiet.2.2,s.registerStep,
    Preserves.slotTraceIdle t (Admin.aqRx h) (fun _ _ hp => input_config (Admin.AqByte.input hp)),
    cpu_frame t.replays ?_⟩
  intro q v seen hp
  have log : HighCopy.Logged (Admin.AqLog h) (storesAt e (raiseSignal (sig k) x)) :=
    fun _ _ => t.journal
  have dma : Direct.HighCert.Dma q := DmaRun.input_dma q hp.1
  have aq : Admin.AqByte h q := log.dma seen dma
  unfold Admin.AqByte Window at aq
  rw [Admin.aqSlot_nat] at aq
  have := hp.2
  omega

end Kernel.Proofs.Direct.RunGuardPhysicalTeardown
