import Kernel.Proofs.RunGuardPhysicalTeardownSetup
import Kernel.Proofs.SysCallAdminXStrong
import Kernel.Proofs.RunServiceGuarded
import Kernel.Proofs.EgressRunPoll

variable [Kernel.Proofs.NetworkConfig]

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

theorem preStep (s : Admin.X.Low.PreTick w e sig h k x y o) :
    SetupStep e sig k x y o := by
  rcases s with s | s | s
  · exact .kernel s.1.1.kernel
  · exact .aq s.secure
  · exact .kernel s.1.1.kernel

theorem pollGuard (hw : valid w) (edge : Edge e sig k x y o)
    (s : Admin.X.PollTick w e sig k x y o) : GuardedCpu w e sig k x y o := by
  rcases s with s | ⟨pause,skip,_⟩ | ⟨_,_,hit,hx,_,mx,_⟩
  · exact .kernel hw s.1.1.kernel s.1.1.safe
  · exact (SlotModel.NetRow.RxTrack.pause hw edge pause skip).guarded
  · exact (SlotModel.NetRow.RxTrack.sample hit hx mx).guarded

theorem adminStep (hw : valid w) (edge : Edge e sig k x y o)
    (s : Admin.X.Low.AdminTickS w e sig h r k x y o) :
    SetupStep e sig k x y o ∨ NicBar.SlotRetirement w e sig 0x209e16 Reg.aqDb 0 k x y o := by
  rcases s.tick with pre | bell | post
  · exact .inl (preStep pre)
  · cases bell with
    | issue _ done => exact .inr done
    | enter _ pause => exact .inl (.kernel (.inl (.enter pause)))
    | leave _ pause => exact .inl (.kernel (.inl (.leave pause)))
  · exact .inl (.quiet (pollGuard hw edge post).toQuietCpu)

end Kernel.Proofs.Direct.RunGuardPhysicalTeardown
