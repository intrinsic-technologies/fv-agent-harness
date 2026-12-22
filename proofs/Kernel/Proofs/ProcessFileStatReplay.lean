import Kernel.Proofs.ProcessFilesBulk
import Kernel.Proofs.ProcessFilesReplay
import Kernel.Proofs.VisitStatPathLocal

variable [Kernel.Proofs.NetworkConfig]

set_option autoImplicit false
namespace Kernel.Proofs.Direct.SlotModel.HighCert

abbrev StatTrack := FileTrack (fun _ => True)

abbrev statFollow := @FileTrack.follow inferInstance (fun _ => True)

end Kernel.Proofs.Direct.SlotModel.HighCert

namespace Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.VisitStatPath
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.SlotModel.SysTransition (PhysKeep)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

variable {w : InitialWorld} {e : PlatformEnv} {c : PlatformState} {i : Fin 16}

theorem statCopyBefore {proc va stride ret : Addr} (a : Copy32 proc va stride ret (view c))
    (caller : proc = Transport.proc KernelLinkMap.pinned i)
    (ctx : CopyContext w e i c) (target : ret.toNat < 2^30) :
    ∃ n, HighCert.StatTrack w (i ≠ 0) PhysKeep (fun _ => False)
      (UserCopy.Bulk.slotStores true i) (n+1) (view c) (Copy32Result i va ret (view c)) := by
  have hw := ctx.ready.world
  obtain ⟨n,run⟩ :=
    StackCopy.UserCopy.Bulk.fileOut (P := fun _ => True)
      hw (view c).ram i va 32
  refine ⟨n,?_⟩
  have low := copy32Low ctx.resident.tree ctx.resident.backed ctx.resident.present
  have src : Direct.UserCopy.Bulk.user (!true) (view c) = 0x123fed8 := by
    simp [Direct.UserCopy.Bulk.user,a.src]
  apply HighCert.FileTrack.journal_outside
  refine run (a.request caller ctx.resident.layout target) ?_ ?_ id (fun _ => copy32Service)
    SysTransition.phys_kstack (fun _ hp => hp.lt32) copy32Free (fun _ _ => low.offKey hw) a.outside trivial
  · intro _ _
    rw [src]
    exact low.buffers (fun _ => False) true
  · intro _ _
    exact low.journal fun _ _ _ hit => ⟨rfl,hit⟩

end Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.VisitStatPath
