import Kernel.Proofs.ProcessFileBlocksClear
import Kernel.Proofs.ProcessFileBlocksReplies
import Kernel.Proofs.ProcessFilesDomainChdir

namespace Kernel.Proofs.Direct.ProcessFiles.WriteLeaf
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.KernelObjects.Ramfs
open Kernel.Proofs.KernelObjects.FdPipe.Linked (store_frame)
open Direct.ProcessRun (fieldAddr field_nat)
open SlotModel.ProcessRun (chdirStoreRam chdirIncRam)
open SlotModel.FsRun.Paths (chdirWalkScan)
open SlotModel.FsRun.Paths.Remove (putRam)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 480000

theorem CheckedBlocks.chdirStore {m : Ram} (i : Fin 16) {n o : Nat}
    (hn : n < 256) (ho : o < 256) (old : CheckedBlocks m) :
    CheckedBlocks (chdirStoreRam m i n o) := by
  have := field_nat i (off := 724) (by decide)
  have inc := old.header hn (inoRefs m n + 1) (fieldAddr_toNat hn (c := 32) (by decide))
    (by decide) (by decide)
  have cwd : CheckedBlocks (chdirIncRam m i n) :=
    inc.outside (store_frame _ (fieldAddr i 724) (BitVec.ofNat 32 n) (by omega)) (.inl (by omega))
  exact cwd.header ho (inoRefs (chdirIncRam m i n) o - 1)
    (fieldAddr_toNat ho (c := 32) (by decide)) (by decide) (by decide)

variable [Kernel.Proofs.NetworkConfig]

theorem CheckedBlocks.chdirRow (answer : Regular.AfterAnswer CheckedBlocks) :
    Regular.CallRow CheckedBlocks (fun nr => nr = 16) := by
  refine Regular.chdirRow (P := CheckedBlocks) (fun fr old => old.read fr) CheckedBlocks.chdirStore ?_ answer
  intro m o _ hi fs old
  exact old.scan hi (chdirWalkScan (by decide) hi fs 2048 (Nat.le_refl _))

theorem CheckedBlocks.rmdirRow (answer : Regular.AfterAnswer CheckedBlocks) :
    Regular.CallRow CheckedBlocks (fun nr => nr = 13) := by
  refine Regular.rmdirRow (P := CheckedBlocks) (fun fr old => old.read fr) ?_ answer
  intro m n v bp _ hi old effect out
  have stack : CheckedBlocks (putRam m v) :=
    (old.header hi (0#64) (fieldAddr_toNat hi (c := 24) (by decide))
      (by decide) (by decide)).outside (store_frame _ 0x123fef8 0x2048e1#64 (by decide)) (.inr (by decide))
  exact stack.release hi ⟨by decide,by decide⟩ effect out

end Kernel.Proofs.Direct.ProcessFiles.WriteLeaf
