import Kernel.Proofs.ProcessFilesChmodRowSpec
import Kernel.Proofs.ProcessFilesReadValue

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFiles.Regular
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Proofs.Checked.Execution
open SlotModel.SysSeek (ReadByte)
open SlotModel.FsRun.FamilyFiles (scratchRecords)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 450000

theorem chmodPreserved : ChmodPreserved := by
  intro P stable update w e sig b j i n ip t c _ _ stop old
  obtain ⟨_,_,_,_,h,arr,_,y,z,pre,_,result,mt⟩ := stop
  have first : Frame ReadByte h.cpu.external y.ram := by
    apply (scratchRecords pre.frame).mono
    rintro p (hp | hp)
    · exact hp.records
    exact ⟨by omega,by omega⟩
  have before := stable (arr.records.trans first) old
  have last : Frame ReadByte z.ram c.cpu.external := mt.mem.mono fun _ hp => ReadByte.input hp
  apply stable last
  rcases result with ⟨_,_,back⟩ | ⟨_,_,_,hi,_,back⟩
  · rw [back.ram]
    exact before
  rw [back.ram]
  exact update hi _ before

end Kernel.Proofs.Direct.ProcessFiles.Regular
