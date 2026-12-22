import Kernel.Proofs.ProcessFilesRenameMove
import Kernel.Proofs.ProcessFilesBirth

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Rename.Trace
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.KernelObjects.Ramfs
open Kernel.Proofs.Direct.ProcessFiles (Fields Survive)
open Paths.Remove (detached)
open Paths (nameUpdate)
open Paths.Remove (Untouched Change)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 550000

variable {m n r : Ram} {o t j d i : Nat}

def Payload (m n : Ram) : Prop :=
  ∀ i, i < 256 → inoId n i ≠ 0 → ∀ c bits : Nat,
    (c + bits / 8 ≤ 24 ∨ 104 ≤ c ∧ c + bits / 8 ≤ 8296) →
    memLoad m (inodeAddr i + BitVec.ofNat 64 c) bits =
      memLoad n (inodeAddr i + BitVec.ofNat 64 c) bits

theorem Payload.id (h : Payload m n) (hi : i < 256) (live : inoId n i ≠ 0) :
    inoId m i = inoId n i := by
  have eq := h i hi live 0 64 (by decide)
  rw [BitVec.add_zero] at eq
  exact eq

theorem Payload.block (h : Payload m n) (hi : i < 256) (live : inoId n i ≠ 0)
    (hj : j < 2048) : inoBlk m i j = inoBlk n i j := by
  have eq := h i hi live (104 + 4 * j) 32 (by omega)
  unfold inodeAddr at eq
  rw [← BitVec.ofNat_add,← Nat.add_assoc] at eq
  exact eq

theorem Payload.trans (h : Payload m n) (g : Payload n r) : Payload m r := by
  intro i hi live c bits range
  have old : inoId n i ≠ 0 := by rw [g.id hi live]; exact live
  exact (h i hi old c bits range).trans (g i hi live c bits range)

theorem Payload.ofSurvive (h : Survive m n) : Payload m n :=
  fun i hi live c bits _range => h i hi (.inr live) c bits (by omega)

theorem Payload.table (f : Frame (Window 0x222ae0 0x206800) m n) : Payload m n :=
  .ofSurvive (.of_frame f)

theorem Payload.store {a : Addr} {k c : Nat} (value : BitVec k) (hi : i < 256)
    (addr : a.toNat = (inodeAddr i).toNat + c) (lo : 24 ≤ c) (fit : c + k / 8 ≤ 104) :
    Payload m (memStore m a value) := by
  intro j hj _ d bits range
  have := inodeAddr_bounds hi
  have := inodeAddr_bounds hj
  have db := fieldAddr_toNat hj (c := d) (by omega)
  exact (load_store_apart m value (by omega)
    (apart_ino hi hj addr db (by omega) (l := bits / 8) (by omega) (by omega))
    (by omega) (Nat.le_refl _)).symm

theorem NameStores.payload (h : NameStores o m j n) (ho : o < 256) : Payload m n := by
  have one {a : Ram} {k : Nat} (small : k ≤ 60) (v : BitVec 8) :
      Payload a (nameUpdate a o k v) := by
    have addr := Resolve.field_toNat ho (k := k) (by omega)
    exact Payload.store v ho (c := 40+k) (addr.trans (Nat.add_assoc _ _ _)) (by omega) (by omega)
  induction h with
  | nul small _ => exact one (Nat.le_of_lt small) _
  | limit => exact one (by decide) _
  | step small _ _ ih => exact (one (Nat.le_of_lt small) _).trans ih

theorem Unchanged.table (h : Unchanged m n) : Frame (Window 0x222ae0 0x206800) m n := by
  rcases h with rfl | rfl
  · exact .refl _
  exact (callFrame m).mono fun p hp => by unfold Window at *; omega

theorem changeOther (ch : Change t 0x123fed8 m n) (ht : t < 256) (hi : i < 256)
    (diff : t ≠ i) : Fields m n i := by
  have := inodeAddr_bounds hi
  have := inodeAddr_apart ht hi diff
  refine Fields.of_slot hi (ch.frame.mono ?_)
  intro p hp
  unfold Untouched Window
  unfold Window at hp
  simp only [BitVec.reduceToNat]
  omega

theorem Released.survive (h : Released m t n) :
    ∃ a, Unchanged m a ∧ Survive (detached a t) n := by
  obtain ⟨_,ht,a,fr,_,eff,out⟩ := h
  have stack : Frame (Window 0x222ae0 0x206800) (detached a t)
      (memStore (detached a t) 0x123fed8 (0x204cd7#64)) := by
    refine Frame.afterWrite _ _ _ (Frame.refl _) (by decide) ?_
    intro p hp lo hi
    unfold Window at hp
    simp only [BitVec.reduceToNat] at lo hi
    omega
  exact ⟨a,fr,(Survive.of_frame stack).trans (Survive.release eff ht ⟨by decide,by decide⟩ out)⟩

theorem Released.payload (h : Released m t n) : Payload m n := by
  obtain ⟨a,fr,keep⟩ := h.survive
  have drop : Payload a (detached a t) :=
    Payload.store (0#64) h.2.1 (fieldAddr_toNat h.2.1 (c := 24) (by decide)) (by decide) (by decide)
  exact ((Payload.table fr.table).trans drop).trans (.ofSurvive keep)

theorem Edited.payload (h : Edited m o t d n) (ho : o < 256) : Payload m n := by
  obtain ⟨a,prep,stores⟩ := h
  have first : Payload m a := by
    rcases prep with ⟨_,rfl⟩ | rel
    · exact .table (.refl _)
    exact rel.payload
  have parent : Payload a (parentRam a o d) :=
    Payload.store (BitVec.ofNat 32 d) ho (fieldAddr_toNat ho (c := 24) (by decide))
      (by decide) (by decide)
  exact (first.trans parent).trans (stores.payload ho)

end Kernel.Proofs.Direct.SlotModel.FsRun.Rename.Trace
