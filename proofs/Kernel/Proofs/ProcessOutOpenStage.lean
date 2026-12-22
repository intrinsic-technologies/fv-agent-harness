import Kernel.Proofs.ProcessOutOpenFollow
import Kernel.Proofs.ProcessFilesMkdir

namespace Kernel.Proofs.Direct.ProcessOutside.OpenVisit
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.KernelObjects.Ramfs
open Kernel.Proofs.Direct.FsRun.Paths (OtherRecords)
open SlotModel.FsRun
open SlotModel.FsRecovery.Close (ReleaseAll)
open NetRun.DenialVisit (Widen)
open Direct.LoaderBoundary (Avoids)
open ProcessFiles
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 550000

variable {i c j k : Nat} {a : Addr} {x : BitVec k} {m n r : Ram}

def Stage (i c : Nat) (p : Addr) : Prop :=
  Widen ReleaseAll p ∨ OtherRecords i p ∨ Window ((inodeAddr i).toNat + c) 4 p

theorem Stage.input (hi : i < 256) (hc : c ≤ 28) (p : Addr) (h : Stage i c p) : Inputs p := by
  rcases h with old | records | field
  · exact SlotModel.FsRun.SysOpen.release_input p old
  · exact Direct.FsRun.Records.input records.1
  have := inodeAddr_bounds hi
  unfold Window at field
  exact SlotModel.Workspace.input (.inl ⟨by omega,by omega⟩)

theorem Stage.read (hi : i < 256) (hc : c ≤ 28) (fr : Frame (Stage i c) m n) :
    memLoad n (inodeAddr i + BitVec.ofNat 64 c) 32 =
      memLoad m (inodeAddr i + BitVec.ofNat 64 c) 32 := by
  have := inodeAddr_bounds hi
  have pos := fieldAddr_toNat hi (c := c) (by omega)
  refine fr.load ⟨by omega,by omega,?_⟩
  intro p lo up
  exact .inr (.inr ⟨by omega,by omega⟩)

theorem Stage.unlinked (lo : 4 ≤ i) (hi : i < 256) (zero : inoNlink m i = 0)
    (start : Frame (Stage i 28) m n) (step : Frame (Stage i 28) n r) : Update n r := by
  refine Update.slot lo hi (step.mono fun _ h => .inr (.inl h)) ?_
  have links : inoNlink r i = 0 := (Stage.read hi (by decide) (start.trans step)).trans zero
  intro _ linked
  exact absurd (links.symm.trans linked) (by decide)

theorem Stage.published (lo : 4 ≤ i) (hi : i < 256) (parent : 3 ≤ (inoParent m i).toNat)
    (start : Frame (Stage i 24) m n) (step : Frame (Stage i 24) n r) : Update n r := by
  refine Update.slot lo hi (step.mono fun _ h => .inr (.inl h)) ?_
  have same : inoParent r i = inoParent m i := Stage.read hi (by decide) (start.trans step)
  intro _ _
  rw [same]
  exact parent

theorem Stage.store (lo : 0x222ae0 ≤ a.toNat) (endAt : a.toNat + k/8 ≤ 0x4292e8)
    (slot : (inodeAddr i).toNat ≤ a.toNat ∧ a.toNat+k/8 ≤ (inodeAddr i).toNat+8296 ∨
      0x4292e0 ≤ a.toNat)
    (field : a.toNat+k/8 ≤ (inodeAddr i).toNat+c ∨ (inodeAddr i).toNat+c+4 ≤ a.toNat) :
    Avoids (Stage i c) (Write.store a x).journal := by
  have old := Paths.inodeStore (v := x) lo endAt
  have extra : Avoids (fun p => OtherRecords i p ∨
      Window ((inodeAddr i).toNat + c) 4 p) (Write.store a x).journal := by
    refine .store old.1 ?_ (by omega)
    rintro p win (records | keep)
    · unfold OtherRecords Window at records
      unfold Window at win
      omega
    · unfold Window at win keep
      omega
  refine ⟨old.1,?_⟩
  rintro p v mem (release | guard)
  · exact old.2 p v mem (SlotModel.FsRun.SysOpen.widen_kept p release)
  · exact extra.2 p v mem guard

theorem Stage.fieldStore (hi : i < 256) (off : Nat) (fit : off+k/8 ≤ 8296)
    (miss : off+k/8 ≤ c ∨ c+4 ≤ off) :
    Avoids (Stage i c) (Write.store (inodeAddr i + BitVec.ofNat 64 off) x).journal := by
  have := inodeAddr_bounds hi
  have pos := fieldAddr_toNat hi (c := off) (by omega)
  exact Stage.store (by omega) (by omega) (.inl (by omega)) (by omega)

theorem Stage.nameStore {v : BitVec 8} (hi : i < 256) (hj : j ≤ 60) :
    Avoids (Stage i 24) (Write.store (Resolve.nameField i + bump j) v).journal := by
  have := inodeAddr_bounds hi
  have pos := Resolve.field_toNat hi (k := j) (by omega)
  exact Stage.store (by omega) (by omega) (.inl (by omega)) (.inr (by omega))

end Kernel.Proofs.Direct.ProcessOutside.OpenVisit
