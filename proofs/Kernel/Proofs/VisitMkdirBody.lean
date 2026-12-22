import Kernel.Proofs.VisitMkdirDispatch
import Kernel.Proofs.FamilyPathsSlotSegments
import Kernel.Proofs.NicAdminMacFillSlot
import Kernel.Proofs.FamilyPathsResolveCallerSlot
import Kernel.Proofs.RoleLoaderDebugProtected

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Paths.VisitMkdir
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.KernelObjects.Ramfs (inodeAddr inodeAddr_bounds)
open Kernel.Proofs.Direct.ProcessRun (Regs)
open Kernel.Proofs.Direct.RunGuardCold.Fresh (SegEnd HistKept EndAt)
open Kernel.Proofs.Direct.SlotModel.SysTransition (IssuedCall AtDispatchEntry PidStep)
open Direct.LoaderBoundary (AvoidCert)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {a b h : PlatformState} {j k l n : Nat} {i : Fin 16} {ip : Addr} {x y : View}
  {m : Ram} {rs : Regs}

theorem clearTrackS {t : Nat} (h : MkdirFill m t x) (mt : Matches x y) (hi : t < 256) :
    Resolve.CopyTrackS w (Direct.Fill.cost 8296) y (MkdirCleared m t) := by
  have call := h.actual mt
  have bounds := inodeAddr_bounds hi
  have save : ∀ j, j < 8 → ¬ StackCopy.PhysKeep (y.regs[4] - 8#64 + BitVec.ofNat 64 j) := by
    intro j hj
    rw [call.sp]
    change ¬ StackCopy.PhysKeep (0x123feb0 + BitVec.ofNat 64 j)
    have ea := addr_sum 0x123feb0 j (by simp only [BitVec.reduceToNat]; omega)
    simp only [BitVec.reduceToNat] at ea
    exact Resolve.physOff (by omega) (.inr (by omega))
  have dest : ∀ j, j < 8296 → ¬ StackCopy.PhysKeep (inodeAddr t + bump j) := by
    intro j hj
    have ea : (inodeAddr t + bump j).toNat = (inodeAddr t).toNat + j :=
      addr_sum _ j (by omega)
    exact Resolve.physOff (by omega) (.inl (by omega))
  refine (StackCopyS.Local.Kernel.Proofs.Direct.SlotModel.StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.Fill.run_keepTameP
    (w := w) (C := True) (D := fun _ => False) (J := fun _ _ => False)
    call (by decide) (by decide) (fun _ => by omega) (fun _ => by omega) save dest).weaken ?_
  exact fun _ post => h.cleared mt post.1

variable [Kernel.Proofs.NetworkConfig]

theorem clearPlanS {t : Nat} (h : MkdirFill m t x) (mt : Matches x (view a)) (hi : t < 256)
    (handler : KernelHandler w e sig) (rd : HighCert.Ready w e a) (ks : KernelState a) :
    Resume.PlanCost e sig (Resolve.CopyTickS w e sig) (Direct.Fill.cost 8296) k a
      (fun _ => HighCert.KernelResult (fun _ => False) w e a (MkdirCleared m t)) :=
  Resolve.copyFollowS handler rd ks (.refl _) (.refl _) (clearTrackS h mt hi)

end Kernel.Proofs.Direct.SlotModel.FsRun.Paths.VisitMkdir
