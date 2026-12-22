import Kernel.Proofs.AssemblyStrongFirst
import Kernel.Proofs.AssemblyStrongDispatch
import Kernel.Proofs.AssemblyStrongPark
import Kernel.Proofs.RunServiceParkPause
import Kernel.Proofs.SysCallFcntlStages

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold.Fresh
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions
open Assembly.Slice (StrongTick)
open SlotModel.SysTransition (PidStep)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y : PlatformState} {k : Nat} {o : StepObs}

abbrev HistKept := SlotModel.SysTransition.History.Protected

omit [Kernel.Proofs.NetworkConfig] in
theorem kept_roles (p : Addr) (hp : ProcessRun.RoleBytes p) : HistKept p := .inl (.inl (.inr hp))

omit [Kernel.Proofs.NetworkConfig] in
theorem kept_files (p : Addr) (hp : Registry.fileBytes p) : HistKept p := .inr hp

def Tick (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState) : Check :=
  fun t x y o => PidStep w e sig t x y o ∨ Registry.PC.Avoid.Step HistKept w e sig t x y o ∨
    StrongParkTick w e sig b t x y o

theorem Tick.strong (h : Tick w e sig b k x y o) : StrongTick w e sig b k x y o := by
  rcases h with pid | av | park
  · exact Assembly.Slice.StrongTick.pid pid b
  · exact Assembly.Slice.StrongTick.avoid av kept_roles b
  · exact park.strong

theorem Tick.park (hw : valid w) (h : Tick w e sig b k x y o) : ParkTick w e sig b k x y o := by
  rcases h with pid | av | park
  · have s := Assembly.Slice.StrongTick.pid pid b
    exact ⟨s.1.1,s.1.2,ProcessRun.RoleStep.frame pid.roleFrame,pid.skip,pid.guarded hw,
      FsRun.ChannelEdge.of_frame pid.skip pid.files⟩
  · have s := Assembly.Slice.StrongTick.avoid av kept_roles b
    exact ⟨s.1.1,s.1.2,ProcessRun.RoleStep.frame (av.1.frame.mono kept_roles),av.2,
      (Altered.Step.ofAvoid av kept_roles).guarded hw,
      FsRun.ChannelEdge.of_frame av.2 (av.1.frame.mono kept_files)⟩
  · exact park.1

end Kernel.Proofs.Direct.RunGuardCold.Fresh
