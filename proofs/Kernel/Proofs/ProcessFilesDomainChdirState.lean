import Kernel.Proofs.ProcessFilesDomainClear
import Kernel.Proofs.NicAdminChdirBodyGrant

namespace Kernel.Proofs.Direct.ProcessFiles
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.KernelObjects.Ramfs
open Kernel.Proofs.KernelObjects.FdPipe.Linked (store_frame)
open Direct.ProcessRun (fieldAddr field_nat)
open SlotModel.ProcessRun (chdirStoreRam chdirClearRam chdirIncRam)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 450000

theorem Domain.chdirStore {m : Ram} (i : Fin 16) {n o : Nat} (hn : n < 256)
    (ho : o < 256) (old : Domain m) : Domain (chdirStoreRam m i n o) := by
  have := field_nat i (off := 724) (by decide)
  have inc := old.store hn (inoRefs m n + 1) (fieldAddr_toNat hn (c := 32) (by decide))
    (by decide) (.inr (.inl (by decide)))
  have cwd : Domain (chdirIncRam m i n) :=
    inc.outside (store_frame _ (fieldAddr i 724) (BitVec.ofNat 32 n) (by omega)) (.inl (by omega))
  exact cwd.store ho (inoRefs (chdirIncRam m i n) o - 1)
    (fieldAddr_toNat ho (c := 32) (by decide)) (by decide) (.inr (.inl (by decide)))

theorem Domain.chdirFree {m : Ram} {o : Nat} (lo : 4 ≤ o) (hi : o < 256)
    (fs : RamfsInv FsRun.poolWords m) (old : Domain m) :
    Domain (chdirClearRam (SlotModel.FsRecovery.Inode.walk m o 2048) o) :=
  old.dropLink lo hi ⟨by decide,by decide⟩ (SlotModel.FsRun.Paths.chdirFreeChange lo hi fs)
    (.inl (clearGeneration hi _))

end Kernel.Proofs.Direct.ProcessFiles
