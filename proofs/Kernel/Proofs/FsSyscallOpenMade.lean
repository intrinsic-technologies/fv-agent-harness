import Kernel.Proofs.FsSyscallOpenTables
import Kernel.Proofs.FamilyPathsMkdirEffects
import Kernel.Proofs.FsSyscallOpenIdentify

namespace Kernel.Proofs.Direct.SlotModel.FsRun.SysOpen
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Proofs.KernelObjects.Ramfs
open Kernel.Proofs.Direct.FsRun (RuntimeTables SameChannels Records)
open Kernel.Proofs.Direct.FsRun.Paths (OtherRecords allocatedTables)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option pp.structureInstances false

variable {m n : Ram} {i : Nat} {x : View} {w : InitialWorld}

theorem openWrites (hi : i < 256) (names : Frame (Paths.nameOutside i) (openHeadRam m i) n) :
    Frame (Paths.mkdirUntouched i) m n := by
  have bounds := inodeAddr_bounds hi
  have count : (0x4292e0#64 : Addr).toNat = 0x4292e0 := rfl
  have mode : (inodeAddr i + 16#64).toNat = (inodeAddr i).toNat + 16 :=
    fieldAddr_toNat hi (c := 16) (by decide)
  have uid : (inodeAddr i + 20#64).toNat = (inodeAddr i).toNat + 20 :=
    fieldAddr_toNat hi (c := 20) (by decide)
  have dir : (inodeAddr i + 24#64).toNat = (inodeAddr i).toNat + 24 :=
    fieldAddr_toNat hi (c := 24) (by decide)
  have link : (inodeAddr i + 28#64).toNat = (inodeAddr i).toNat + 28 :=
    fieldAddr_toNat hi (c := 28) (by decide)
  have link' : (inodeAddr i + 28).toNat = (inodeAddr i).toNat + 28 :=
    fieldAddr_toNat hi (c := 28) (by decide)
  refine Frame.trans ?_ (names.mono ?_)
  · dsimp only [openHeadRam,openIdRam]
    repeat' first
      | exact Frame.refl _
      | (refine Frame.afterWrite _ _ _ ?_ ?_ ?_
         case refine_2 => omega
         case refine_3 =>
           intro p hp lo hi
           unfold Paths.mkdirUntouched Window at hp
           omega)
  · intro p hp
    unfold Paths.mkdirUntouched Window at hp
    unfold Paths.nameOutside Window
    omega

theorem openParentField (r : Ram) (hi : i < 256) :
    inoParent (openHeadRam r i) i = memLoad r 0x123fe94#64 32 := by
  have bounds := inodeAddr_bounds hi
  have count : (0x4292e0#64 : Addr).toNat = 0x4292e0 := rfl
  have mode : (inodeAddr i + 16#64).toNat = (inodeAddr i).toNat + 16 :=
    fieldAddr_toNat hi (c := 16) (by decide)
  have uid : (inodeAddr i + 20#64).toNat = (inodeAddr i).toNat + 20 :=
    fieldAddr_toNat hi (c := 20) (by decide)
  have dir : (inodeAddr i + 24#64).toNat = (inodeAddr i).toNat + 24 :=
    fieldAddr_toNat hi (c := 24) (by decide)
  have link : (inodeAddr i + 28#64).toNat = (inodeAddr i).toNat + 28 :=
    fieldAddr_toNat hi (c := 28) (by decide)
  have link' : (inodeAddr i + 28).toNat = (inodeAddr i).toNat + 28 :=
    fieldAddr_toNat hi (c := 28) (by decide)
  have dir' : (inodeAddr i + 24).toNat = (inodeAddr i).toNat + 24 :=
    fieldAddr_toNat hi (c := 24) (by decide)
  have stack : (0x123fe94#64 : Addr).toNat = 0x123fe94 := rfl
  change memLoad (openHeadRam r i) (inodeAddr i + 24#64) 32 = _
  dsimp only [openHeadRam,openIdRam]
  simp (disch := first | decide | (unfold Separate; omega))
    only [read_back,read_past]

theorem OpenCleared.parent (h : OpenCleared m i x) (hi : i < 256)
    (names : Frame (Paths.nameOutside i) (openHeadRam x.ram i) n) :
    inoParent n i = memLoad m 0x123fe94#64 32 := by
  have bounds := inodeAddr_bounds hi
  have dir : (inodeAddr i + 24).toNat = (inodeAddr i).toNat + 24 :=
    fieldAddr_toNat hi (c := 24) (by decide)
  have field : Inside (Paths.nameOutside i) (inodeAddr i + 24) 4 := by
    refine ⟨by omega,by omega,?_⟩
    intro p lo up
    unfold Paths.nameOutside Window
    omega
  have saved : Inside (openClearOutside i) 0x123fe94#64 4 := by
    refine ⟨by decide,by decide,?_⟩
    intro p lo up
    simp only [BitVec.reduceToNat] at lo up
    exact ⟨SlotModel.Workspace.input (.inr (.inl ⟨by omega,by omega⟩)),
      by unfold Window; omega,by unfold Window; omega⟩
  refine (names.load (n := 32) field).trans ((openParentField _ hi).trans ?_)
  rw [h.frame.load (n := 32) saved]

theorem OpenCleared.zeroWord {a : Addr} {k : Nat} (h : OpenCleared m i x)
    (hi : i < 256) (whole : k % 8 = 0) (lo : (inodeAddr i).toNat ≤ a.toNat)
    (up : a.toNat + k/8 ≤ (inodeAddr i).toNat + 8296) :
    memLoad x.ram a k = 0 := by
  let offset := a.toNat - (inodeAddr i).toNat
  have lim := inodeAddr_bounds hi
  have eq : bump ((inodeAddr i).toNat + offset) = a := by
    apply BitVec.eq_of_toNat_eq
    dsimp only [bump,offset]
    rw [addr_nat (by omega)]
    omega
  have z := Allocation.zero_field (width := k) (offset := offset) h.filled
    (by dsimp only [offset]; omega)
  rw [eq] at z
  exact BusMemory.ValueAt.ram z whole

theorem OpenCleared.zeros (h : OpenCleared m i x) (hi : i < 256)
    (written : Frame (Paths.mkdirUntouched i) x.ram n) :
    inoSize n i = 0 ∧ ∀ r, r < 2048 → inoBlk n i r = 0 := by
  have bounds := inodeAddr_bounds hi
  have size : (inodeAddr i + 8).toNat = (inodeAddr i).toNat + 8 :=
    fieldAddr_toNat hi (c := 8) (by decide)
  constructor
  · unfold inoSize
    refine (written.load (n := 64) ⟨by omega,by omega,?_⟩).trans
      (h.zeroWord hi (by decide) (by omega) (by omega))
    intro p lo up
    unfold Paths.mkdirUntouched Window
    omega
  · intro r hr
    have block := blkAddr_bounds hi hr
    unfold inoBlk
    refine (written.load (n := 32) ⟨by omega,by omega,?_⟩).trans
      (h.zeroWord hi (by decide) (by omega) (by omega))
    intro p lo up
    unfold Paths.mkdirUntouched Window
    omega

theorem OpenCleared.tables (h : OpenCleared m i x) (old : RuntimeTables w m)
    (pos : 0 < i) (hi : i < 256) (free : inoId m i = 0)
    (par : (memLoad m 0x123fe94#64 32).toNat < 256)
    (names : Frame (Paths.nameOutside i) (openHeadRam x.ram i) n) :
    RuntimeTables w n ∧ SameChannels m n := by
  have writes := openWrites hi names
  obtain ⟨size,empty⟩ := h.zeros hi writes
  refine allocatedTables old pos hi free ?_ (by rw [h.parent hi names]; exact par) size empty
  refine (h.frame.mono ?_).trans (writes.mono ?_)
  · intro p hp
    refine ⟨Records.input hp.1,?_,hp.2.1⟩
    have lo := hp.1.2
    unfold Window
    omega
  · intro p hp
    unfold OtherRecords Window at hp
    unfold Paths.mkdirUntouched Window
    omega

end Kernel.Proofs.Direct.SlotModel.FsRun.SysOpen
