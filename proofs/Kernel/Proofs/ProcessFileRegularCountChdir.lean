import Kernel.Proofs.ProcessFileRegularCountMode
import Kernel.Proofs.ProcessFileRegularCountDirectory
import Kernel.Proofs.ProcessFilesDomainChdir

namespace Kernel.Proofs.Direct.ProcessFiles.Regular.Holders
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open Kernel.Proofs.KernelObjects.Ramfs
open Direct.ProcessRun (fieldAddr)
open SlotModel.ProcessRun (chdirStoreRam cwd chdirClearRam)
open SlotModel.FsRun.Paths (chdirStoreKeep_frame ChdirStoreKeep chdirFreeChange)
open SlotModel.FsRun.Paths.Remove (Untouched)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 650000

private theorem swapBoth {m : Ram} (i : Fin 16) {n o : Nat} (hn : n < 256) (ho : o < 256)
    (run : memLoad m (fieldAddr i 688) 32 = 1)
    (was : memLoad m (fieldAddr i 724) 32 = BitVec.ofNat 32 o)
    (mode : (0xf000 : BitVec 32) &&& memLoad m (inodeAddr n + 16) 32 = 0x4000)
    (old : both m) : both (chdirStoreRam m i n o) := by
  constructor
  · refine swap (i := i) hn ho (.inl run) ?_ ?_ old.1
    · unfold cwd
      rw [was, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    intro bound empty
    have zero : inoMode m n &&& 0xf000 = 0 := old.2 ⟨n,hn⟩ bound empty
    have dir : inoMode m n &&& 0xf000 = 0x4000 := by
      rw [BitVec.and_comm]
      exact mode
    exact absurd (zero.symm.trans dir) (by decide)
  intro u high free
  refine viaPrefix u ((chdirStoreKeep_frame m i hn ho).mono ?_) old.2 high free
  intro p hit
  have bn := inodeAddr_toNat hn
  have bo := inodeAddr_toNat ho
  have bu := inodeAddr_toNat u.isLt
  unfold prefixBytes Window at hit
  unfold ChdirStoreKeep Window
  by_cases a : u.val ≤ n <;> by_cases b : u.val ≤ o <;> omega

private theorem dropBoth {m : Ram} {o : Nat} (lo : 4 ≤ o) (hi : o < 256)
    (fs : RamfsInv FsRun.poolWords m) (alive : inoId m o ≠ 0)
    (zero : inoRefs m o ||| inoNlink m o = 0) (old : both m) :
    both (chdirClearRam (SlotModel.FsRecovery.Inode.walk m o 2048) o) := by
  refine ⟨dropCleared lo hi fs alive zero old.1,?_⟩
  intro u high free
  by_cases eq : o = u.val
  · subst o
    exact clearType (SlotModel.FsRecovery.Inode.walk m u.val 2048) u.isLt
  have change := chdirFreeChange lo hi fs
  refine viaPrefix u (change.frame.mono ?_) old.2 high free
  intro p hit
  have bu := inodeAddr_bounds u.isLt
  have apart := inodeAddr_apart hi u.isLt eq
  unfold prefixBytes Window at hit
  unfold Untouched Window
  simp only [BitVec.reduceToNat]
  omega

theorem chdirBoth [Kernel.Proofs.NetworkConfig] (resume : AfterAnswer both) : CallRow both (fun nr => nr = 16) :=
  chdirAccount readBoth replyBoth swapBoth dropBoth resume

end Kernel.Proofs.Direct.ProcessFiles.Regular.Holders
