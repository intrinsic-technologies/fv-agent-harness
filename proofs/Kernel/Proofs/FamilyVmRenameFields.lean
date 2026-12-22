import Kernel.Proofs.FamilyPathsRemoveEffects

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Rename
open X86 X86.Machine X86Proofs X86Proofs.Refine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Proofs.Direct.FsRun (poolWords RuntimeTables)
open Kernel.Proofs.KernelObjects.Ramfs Kernel.Proofs.SymbolRegions
open Paths.Remove (Room Change Untouched)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {words : Nat} {m : Ram} {o : Nat} {s : Addr}

theorem fieldChange (lo : 4 ≤ o) (ho : o < 256) (room : Room s) {c k : Nat} (x : BitVec k)
    {a : Addr} (at_ : a.toNat = (inodeAddr o).toNat + c)
    (from28 : 28 ≤ c) (inHeader : c + k / 8 ≤ 104) :
    Change o s m (memStore m a x) := by
  have bounds := inodeAddr_bounds ho
  refine Change.ofFrame lo ho room ?_ ?_
  · refine Frame.afterWrite _ _ _ (Frame.refl _) (by omega) ?_
    intro p hp l u
    unfold Untouched Window at hp
    omega
  · intro w old
    exact ⟨old.boot.fs.store_hdr ho x at_ inHeader (.inr (.inr from28)),
      old.boot.key.store_hdr ho x at_ inHeader (.inl (by omega))⟩

theorem parentChange (lo : 4 ≤ o) (ho : o < 256) (room : Room s) (v : BitVec 32)
    (hv : v.toNat < 256) :
    Change o s m (memStore m (inodeAddr o + BitVec.ofNat 64 24) v) := by
  have bounds := inodeAddr_bounds ho
  have at_ := fieldAddr_toNat ho (c := 24) (by omega)
  refine Change.ofFrame lo ho room ?_ ?_
  · refine Frame.afterWrite _ _ _ (Frame.refl _) (by omega) ?_
    intro p hp l u
    unfold Untouched Window at hp
    omega
  · intro w old
    exact ⟨old.boot.fs.store_parent ho v hv,
      old.boot.key.store_hdr ho v at_ (by decide) (.inl (by omega))⟩

end Kernel.Proofs.Direct.SlotModel.FsRun.Rename
