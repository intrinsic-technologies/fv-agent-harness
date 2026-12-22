import Kernel.Proofs.ProcessFilePoolReleaseSpec
import Kernel.Proofs.ProcessFileRegularOccupied
import Kernel.Proofs.ProcessFilesRows
import Kernel.Proofs.FsRecoveryForkTables

namespace Kernel.Proofs.Direct.ProcessFilePool

open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open Kernel.Proofs.KernelObjects.FdPipe (openFile)
open ProcessFiles (kind_at object_at generation_read)
open ProcessView.Files (File Description Inode)
set_option autoImplicit false

theorem fileRefs {x : PlatformState} {fd : Nat} {o : Description} {u : Inode}
    (held : File x 1 fd o u) : (openFile x.cpu.external o).refs ≠ 0 := by
  obtain ⟨⟨_,_,_,busy⟩,_⟩ := held
  rw [FsRecovery.file_refs]
  exact fun zero => busy (UInt32.toNat_inj.mp zero)

theorem occupiedAtUser [Kernel.Proofs.NetworkConfig] (account : ProcessFiles.Regular.AtUser ProcessFiles.Regular.Occupied) :
    OccupiedAtUser := by
  intro w e sig b j boot cov user fd o u held
  right
  rw [generation_read]
  exact (account boot cov user).file o (fileRefs held) (kind_at held) u (object_at held)

end Kernel.Proofs.Direct.ProcessFilePool
