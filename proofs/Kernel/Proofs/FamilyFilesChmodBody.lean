import Kernel.Proofs.FamilyFilesResolveEntry
import Kernel.Proofs.FamilyFilesChmodFramed
import Kernel.Proofs.FamilyFilesLeaf

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.RunGuardCold.Fresh (HistKept TickOf SegEnd EndAt)
open Kernel.Proofs.Direct.SlotModel.SysTransition (IssuedCall AtDispatchEntry PidStep)
open Direct.LoaderBoundary (AvoidCert)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b a h c : PlatformState} {j k l t n : Nat} {i : Fin 16} {ip : Addr} {x y : View}

theorem ChmodAt.endAt (out : ChmodAt w (view h) (view c)) (run : SegEnd w e sig b l h t c) :
    EndAt w e sig b l h t c :=
  ⟨run.body,run.ready,run.kernel,run.kept,run.data,run.backing,run.tables,run.memory,run.prior,
    run.mx,out.pc,out.sp,out.bx,out.stride,out.keep,out.files,out.same⟩

end Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles
