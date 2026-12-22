import Kernel.Proofs.ProcessFileRegularLiveReleaseClear
import Kernel.Proofs.ProcessFilesDomainChdir

namespace Kernel.Proofs.Direct.ProcessFiles.Regular.Holders
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open Kernel.Proofs.KernelObjects.Ramfs
open Kernel.Proofs.KernelObjects.FdPipe.Linked (store_frame)
open Direct.ProcessRun (fieldAddr field_nat)
open SlotModel.ProcessRun (chdirStoreRam chdirClearRam chdirIncRam)
open SlotModel.FsRun.Paths.Remove (Untouched)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

theorem parentsSwap {m : Ram} (i : Fin 16) {n o : Nat} (hn : n < 256)
    (ho : o < 256) (old : Parents m) : Parents (chdirStoreRam m i n o) := by
  have := field_nat i (off := 724) (by decide)
  have inc := old.store hn (inoRefs m n + 1) (fieldAddr_toNat hn (c := 32) (by decide))
    (by decide) (.inr (.inl (by decide)))
  have cwd : Parents (chdirIncRam m i n) :=
    inc.outside (store_frame _ (fieldAddr i 724) (BitVec.ofNat 32 n) (by omega)) (.inl (by omega))
  exact cwd.store ho (inoRefs (chdirIncRam m i n) o - 1)
    (fieldAddr_toNat ho (c := 32) (by decide)) (by decide) (.inr (.inl (by decide)))

theorem parentsChdirFree {m : Ram} {o : Nat} (lo : 4 ≤ o) (hi : o < 256)
    (fs : RamfsInv FsRun.poolWords m) (gone : inoNlink m o = 0) (old : Parents m) :
    Parents (chdirClearRam (SlotModel.FsRecovery.Inode.walk m o 2048) o) := by
  have change := SlotModel.FsRun.Paths.chdirFreeChange lo hi fs
  refine old.clearAt ⟨o,hi⟩ gone (clearedTag _ hi) ?_
  intro v ne
  have := inodeAddr_bounds v.isLt
  have := inodeAddr_apart v.isLt hi (fun h => ne (Fin.ext h))
  refine Fields.of_slot v.isLt (change.frame.mono ?_)
  intro p hp
  unfold Untouched Window
  unfold Window at hp
  simp only [BitVec.reduceToNat]
  omega

theorem chdirParents [Kernel.Proofs.NetworkConfig] (answer : AfterAnswer Parents) : CallRow Parents (fun nr => nr = 16) := by
  refine chdirAccount framedParents Parents.replyFrame ?_ ?_ answer
  · intro m i n o hn ho _ _ _ old
    exact parentsSwap i hn ho old
  intro m o lo hi fs _ zero old
  have splitWord : ∀ a b : BitVec 32, a ||| b = 0 → b = 0 := by
    intro a b
    bv_kernel
  exact parentsChdirFree lo hi fs (splitWord _ _ zero) old

end Kernel.Proofs.Direct.ProcessFiles.Regular.Holders
