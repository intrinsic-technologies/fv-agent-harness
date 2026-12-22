import Kernel.Proofs.ProcessFilesWriteLeafRetry
import Kernel.Proofs.ProcessFilesWriteLeafTables
import Kernel.Proofs.ProcessFilesWriteLeafWords

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFiles.WriteLeaf
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open SlotModel.SysSeek (ReadByte)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

theorem tablePlan : TablePlan := by
  intro w e sig a i s ret k C he hw Ci src ready seg kc
  obtain ⟨n,pos,track⟩ := finalTrack hw Ci src
  have park := track.toP.mono
    (K' := SlotModel.SysTransition.NonRow SlotModel.SysTransition.ParkKeep)
    (fun _ hp => SlotModel.SysTransition.NonRow.phys hp)
  refine ⟨n,pos,(SlotModel.SysTransition.followCodeK (i := k)
    (SlotModel.SysTransition.ATrackTP.trapCodeR (e := e) (sig := sig) park)
    (SlotModel.Trap.handler he) ready seg (.refl _) (.refl _)
    (SlotModel.HighCopy.PoolLog.protects hw) Direct.HighCert.Policy.none trivial
    (fun p => SlotModel.SysTransition.TameKcR.pause p fun _ hp => hp.1.nmi) kc).weaken ?_⟩
  rintro _ c ⟨⟨_,rd,sg,kept,dk,cache,back,z,post,rel,stable⟩,code⟩
  refine ⟨⟨⟨rd,sg,kept,dk,cache,back,z,post.counted.raw,rel,stable⟩,code⟩,?_⟩
  intro old
  exact (finalTables src old post).frame
    (rel.direct.mem.mono fun _ hp => ReadByte.input hp)

end Kernel.Proofs.Direct.ProcessFiles.WriteLeaf
