import Kernel.Proofs.NicAdminGetcwdRootBody
import Kernel.Proofs.NicAdminGetcwdNoEntAnswer

namespace Kernel.Proofs.Direct.RunGuardCold.Fresh
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Assembly (Here)
open Assembly.Slice (LaterUser)
open SlotModel.SysTransition (IssuedCall PidStep AtDispatchEntry)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
set_option pp.structureInstances false

theorem rootBadRamKeep (rs : Direct.ProcessRun.Regs) (m : Ram) :
    Frame KeepRec m (SlotModel.ProcessRun.getcwdRootBadRam rs m) := by
  unfold SlotModel.ProcessRun.getcwdRootBadRam SlotModel.ProcessRun.getcwdFrameRam
  repeat' first
    | exact Frame.refl _
    | refine Frame.afterWrite _ _ _ ?_ (by decide) ?_
  all_goals
    intro p hp lo hi
    have := KeepRec.bounds hp
    simp only [BitVec.reduceToNat] at lo hi
    omega

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {j n : Nat} {i : Fin 16} {ip : Addr}

end Kernel.Proofs.Direct.RunGuardCold.Fresh
