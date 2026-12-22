import Kernel.Proofs.RunServiceParkEffects
import Kernel.Proofs.RunServiceCleanupTrap
import Kernel.Proofs.KeyAfterTrapLanding

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y : PlatformState} {k : Nat} {o : StepObs}

theorem ParkTick.pause (hw : valid w) (p : SlotModel.Trap.Interruption w e sig k x y o)
    (ctrl : RunControl x) (skip : Registry.PC.skip x) : ParkTick w e sig b k x y o := by
  have chk : SlotModel.Trap.Checked w e sig k x y o := .inl p
  have stable : ∀ q, Registry.PC.Journal.kept q → Resume.StableByte w q :=
    fun _ hq => Inputs.stable hw (Registry.PC.Journal.kept_input hq)
  have fr := (p.guarded (P := Registry.PC.Journal.kept) stable).2.2
  have mmio : o.mmioWrites = [] := chk.live.quiet.2.2
  refine ⟨⟨⟨chk.priv.1,ctrl,chk.run,chk.modelReplay,.inl chk.live.uart⟩,
    KeyHandoff.trap_checked chk⟩,NicAdmin.Mac.RestTick.quiet p.beforeStore mmio,
    ProcessRun.RoleStep.frame (fr.mono fun _ hq => .inl hq),skip,
    RunService.GuardedCpu.cleanup hw (SlotModel.FaultDispatch.CleanupStep.trap chk)
      (RunService.FlagSkip.interruption p),
    FsRun.ChannelEdge.of_frame skip (fr.mono fun _ hq => .inr hq)⟩

end Kernel.Proofs.Direct.RunGuardCold
