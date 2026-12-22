import Kernel.Proofs.ProcessFilesOpenEffectFields
import Kernel.Proofs.ProcessFilesOpenEffectCreate
import Kernel.Proofs.FsSyscallOpenMade

namespace Kernel.Proofs.Direct.ProcessFiles.OpenResult
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.KernelObjects.Ramfs
open SlotModel.FsRun
open SlotModel.FsRun.SysOpen
open Direct.FsRun.Paths (OtherRecords otherInode)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

variable {m n : Ram} {i : Nat} {x : View}

theorem headerWords (m : Ram) (hi : i < 256) :
    inoId (openHeadRam m i) i = Paths.nextInode m ∧
    inoMode (openHeadRam m i) i = memLoad m 0x123fe90#64 32 ∧
    inoUid (openHeadRam m i) i = memLoad m 0x123fe8c#64 32 ∧
    inoNlink (openHeadRam m i) i = 1 := by
  have bounds := inodeAddr_bounds hi
  have count : (0x4292e0#64 : Addr).toNat = 0x4292e0 := rfl
  have mode : (inodeAddr i + 16#64).toNat = (inodeAddr i).toNat + 16 :=
    fieldAddr_toNat hi (c := 16) (by decide)
  have uid : (inodeAddr i + 20#64).toNat = (inodeAddr i).toNat + 20 :=
    fieldAddr_toNat hi (c := 20) (by decide)
  have dir : (inodeAddr i + 24#64).toNat = (inodeAddr i).toNat + 24 :=
    fieldAddr_toNat hi (c := 24) (by decide)
  have link : (inodeAddr i + 28).toNat = (inodeAddr i).toNat + 28 :=
    fieldAddr_toNat hi (c := 28) (by decide)
  have a : (0x123fe90#64 : Addr).toNat = 0x123fe90 := rfl
  have b : (0x123fe8c#64 : Addr).toNat = 0x123fe8c := rfl
  change memLoad (openHeadRam m i) (inodeAddr i) 64 = _ ∧
    memLoad (openHeadRam m i) (inodeAddr i + 16#64) 32 = _ ∧
    memLoad (openHeadRam m i) (inodeAddr i + 20#64) 32 = _ ∧
    memLoad (openHeadRam m i) (inodeAddr i + 28) 32 = 1#32
  dsimp only [openHeadRam,openIdRam]
  refine ⟨?_,?_,?_,?_⟩ <;>
    simp (disch := first | decide | (unfold Separate; omega)) only [read_back,read_past]

theorem namedWords (h : OpenCleared m i x) (hi : i < 256)
    (names : Frame (Paths.nameOutside i) (openHeadRam x.ram i) n) :
    inoId n i = Paths.nextInode m ∧ inoMode n i = memLoad m 0x123fe90 32 ∧
    inoUid n i = memLoad m 0x123fe8c 32 ∧ inoNlink n i = 1 := by
  have bounds := inodeAddr_bounds hi
  have head : Inside (Paths.nameOutside i) (inodeAddr i) 32 := by
    refine ⟨by omega,by omega,?_⟩
    intro p lo up
    unfold Paths.nameOutside Window
    omega
  have saved : Inside (openClearOutside i) 0x123fe8c 8 := by
    refine ⟨by decide,by decide,?_⟩
    intro p lo up
    simp only [BitVec.reduceToNat] at lo up
    exact ⟨SlotModel.Workspace.input (.inr (.inl ⟨by omega,by omega⟩)),
      by unfold Window; omega,by unfold Window; omega⟩
  have counter : Inside (openClearOutside i) 0x4292e0 8 := by
    refine ⟨by decide,by decide,?_⟩
    intro p lo up
    simp only [BitVec.reduceToNat] at lo up
    exact ⟨SlotModel.Workspace.input (.inl ⟨by omega,by omega⟩),
      by unfold Window; omega,by unfold Window; omega⟩
  obtain ⟨id,mode,uid,links⟩ := headerWords x.ram hi
  have a := names.load (n := 64) (head.sub 0 8 (by decide))
  have b := h.frame.load (n := 32) (saved.sub 0 4 (by decide))
  have c : memLoad x.ram 0x123fe90 32 = memLoad m 0x123fe90 32 :=
    h.frame.load (n := 32) (saved.sub 4 4 (by decide))
  rw [BitVec.add_zero] at a b
  exact ⟨a.trans (id.trans (h.frame.load (n := 64) counter)),
    (names.load (n := 32) (head.sub 16 4 (by decide))).trans (mode.trans c),
    (names.load (n := 32) (head.sub 20 4 (by decide))).trans (uid.trans b),
    (names.load (n := 32) (head.sub 28 4 (by decide))).trans links⟩

theorem otherSlots (h : OpenCleared m i x) (hi : i < 256)
    (names : Frame (Paths.nameOutside i) (openHeadRam x.ram i) n) : Rest m n i := by
  have writes := openWrites hi names
  have fr : Frame (OtherRecords i) m n := by
    refine (h.frame.mono ?_).trans (writes.mono ?_)
    · intro p hp
      refine ⟨FsRun.Records.input hp.1,?_,hp.2.1⟩
      have lo := hp.1.2
      unfold Window
      omega
    · intro p hp
      unfold OtherRecords Window at hp
      unfold Paths.mkdirUntouched Window
      omega
  intro j hj ne off bits range
  exact (fr.load (n := bits) ((otherInode hi hj ne.symm).sub off (bits/8) (by omega))).symm

end Kernel.Proofs.Direct.ProcessFiles.OpenResult
