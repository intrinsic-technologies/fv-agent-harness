import Kernel.Proofs.ProcessFileSparse
import Kernel.Proofs.ProcessFilesWriteLeafMap
import Kernel.Proofs.ProcessFileBlocksWrite
import Kernel.Proofs.RunServiceRamfsWriteSize

namespace Kernel.Proofs.Direct.ProcessFiles.WriteLeaf
open X86.Machine X86Proofs Kernel.Proofs.KernelObjects.Ramfs
open FsRun SlotModel.RamfsWrite SlotModel.ColdGuardWrite
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {m r : Ram} {i k j n : Nat} {off len : Addr}

theorem Live.frame (live : Live m) (fr : Frame Metadata m r) : Live r := by
  intro a l ha hl nz
  rw [modelSlot fr ha hl] at nz
  rw [modelSize fr ha]
  exact live a l ha hl nz

def InProgress (m : Ram) (i : Nat) (off : Addr) (k : Nat) : Prop :=
  ∀ a l, a < 256 → l < 2048 → inoBlk m a l ≠ 0 →
    4096 * l < (inoSize m a).toNat ∨
    (a = i ∧ 0 < k ∧ 4096 * l < off.toNat + k)

theorem Live.start (live : Live m) : InProgress m i off 0 :=
  fun a l ha hl nz => .inl (live a l ha hl nz)

theorem InProgress.step (other : PickOther) (size : PickSize)
    (fs : RamfsInv poolWords m) (hi : i < 256)
    (room : off.toNat + len.toNat ≤ 0x800000) (more : k < len.toNat)
    (pick : GetBlock i off k m r n) (old : InProgress m i off k) :
    InProgress r i off (k + chunkLen off len k) := by
  have idx := blockBound room more
  have pos := (chunkBounds off more).1
  intro a l ha hl nz
  by_cases here : a = i ∧ l = blockIndex off k
  · refine .inr ⟨here.1,by omega,?_⟩
    rw [here.2,blockIndex]
    omega
  rw [other fs hi idx pick ha hl here] at nz
  rw [size fs hi idx pick ha]
  rcases old a l ha hl nz with prior | ⟨same,positive,lt⟩
  · exact .inl prior
  exact .inr ⟨same,by omega,by omega⟩

theorem InProgress.rounds (bounds : PickBounds) (other : PickOther) (size : PickSize)
    (hi : i < 256) (room : off.toNat + len.toNat ≤ 0x800000)
    (path : Rounds i off len m k r j n) (fs : RamfsInv poolWords m)
    (old : InProgress m i off k) :
    RamfsInv poolWords r ∧ InProgress r i off j := by
  induction path with
  | complete _ => exact ⟨fs,old⟩
  | short _ _ _ => exact ⟨fs,old⟩
  | step more pick _ ih =>
    exact ih (bounds fs hi (blockBound room more) pick)
      (InProgress.step other size fs hi room more pick old)

private theorem sizeStoreBlock (hi : i < 256) {a l : Nat}
    (ha : a < 256) (hl : l < 2048) (v : Addr) :
    inoBlk (memStore m (inodeAddr i + 8) v) a l = inoBlk m a l := by
  have si : (inodeAddr i + 8).toNat = (inodeAddr i).toNat + 8 :=
    fieldAddr_toNat hi (c := 8) (by decide)
  have := inodeAddr_bounds hi
  have := inodeAddr_bounds ha
  have := blkAddr_bounds ha hl
  unfold inoBlk
  apply read_past
  unfold Separate
  by_cases eq : i = a
  · subst i
    omega
  have := inodeAddr_apart hi ha eq
  omega

private theorem sizeStoreOther (hi : i < 256) {a : Nat} (ha : a < 256)
    (ne : a ≠ i) (v : Addr) :
    inoSize (memStore m (inodeAddr i + 8) v) a = inoSize m a := by
  have si : (inodeAddr i + 8).toNat = (inodeAddr i).toNat + 8 :=
    fieldAddr_toNat hi (c := 8) (by decide)
  have sa : (inodeAddr a + 8).toNat = (inodeAddr a).toNat + 8 :=
    fieldAddr_toNat ha (c := 8) (by decide)
  have := inodeAddr_bounds hi
  have := inodeAddr_bounds ha
  have := inodeAddr_apart ha hi ne
  unfold inoSize
  exact read_past _ _ _ _ _ (by unfold Separate; omega)

theorem InProgress.finish (hi : i < 256) (fits : off.toNat + k ≤ 0x800000)
    (fs : RamfsInv poolWords m) (loop : InProgress m i off k) :
    RamfsInv poolWords (resized m i off k) ∧ Live (resized m i off k) := by
  unfold resized
  split
  · rename_i small
    refine ⟨fs,?_⟩
    intro a l ha hl nz
    rcases loop a l ha hl nz with prior | ⟨same,positive,lt⟩
    · exact prior
    rw [same]
    omega
  · rename_i grows
    have endPos : (off + bump k).toNat = off.toNat + k := addr_sum _ _ (by omega)
    refine ⟨fs.store_size hi _ (by omega),?_⟩
    intro a l ha hl nz
    rw [sizeStoreBlock hi ha hl] at nz
    have prev := loop a l ha hl nz
    by_cases same : a = i
    · subst a
      unfold inoSize
      rw [word64_at,endPos]
      omega
    rw [sizeStoreOther hi ha same]
    exact prev.resolve_right (fun h => same h.1)

end Kernel.Proofs.Direct.ProcessFiles.WriteLeaf
