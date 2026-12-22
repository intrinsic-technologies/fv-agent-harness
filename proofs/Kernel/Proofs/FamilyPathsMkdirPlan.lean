import Kernel.Proofs.FamilyPathsMkdirSuccess
import Kernel.Proofs.FamilyPathsSegments
import Kernel.Proofs.FamilyFilesResolveEntry
import Kernel.Proofs.FamilyPathsMkdirPrepare
import Kernel.Proofs.NicAdminMacFillRxCheck

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Paths
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.ProcessRun (Regs)
open Kernel.Proofs.Direct.RunGuardCold.Fresh (SegEnd)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 450000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {a : PlatformState} {k : Nat} {i : Fin 16} {x y : View} {m : Ram} {rs : Regs}

theorem MkdirCall.scratch (h : MkdirCall i rs m x) (mt : Matches x y) :
    Frame (fun p => Inputs p ∧ ¬ FamilyFiles.Scratch p) m y.ram := by
  refine (h.frame.mono ?_).trans (mt.mem.mono fun _ hp => hp.1)
  intro p hp hit
  apply hp.2
  left
  unfold Window at hit ⊢
  omega

end Kernel.Proofs.Direct.SlotModel.FsRun.Paths
