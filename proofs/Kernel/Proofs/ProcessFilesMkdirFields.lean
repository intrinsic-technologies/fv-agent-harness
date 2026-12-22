import Kernel.Proofs.ProcessFilesMkdir

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Paths
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.KernelObjects.Ramfs
open Kernel.Proofs.Direct.ProcessRun (Regs fieldAddr field_nat)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable {m n : Ram} {i : Nat} {x : View}

theorem mkdirHeaderFields (m : Ram) (hi : i < 256) :
    inoId (mkdirHeader m i) i = nextInode m ∧
    inoMode (mkdirHeader m i) i = (memLoad m 0x123fed0 64).setWidth 32 ∧
    inoUid (mkdirHeader m i) i = memLoad m 0x123fee4 32 ∧
    inoNlink (mkdirHeader m i) i = 1 := by
  have bounds := inodeAddr_bounds hi
  have count : (0x4292e0 : Addr).toNat = 0x4292e0 := rfl
  have mode : (inodeAddr i + 16).toNat = (inodeAddr i).toNat + 16 :=
    fieldAddr_toNat hi (c := 16) (by decide)
  have uid : (inodeAddr i + 20).toNat = (inodeAddr i).toNat + 20 :=
    fieldAddr_toNat hi (c := 20) (by decide)
  have dir : (inodeAddr i + 24).toNat = (inodeAddr i).toNat + 24 :=
    fieldAddr_toNat hi (c := 24) (by decide)
  have link : (inodeAddr i + 28).toNat = (inodeAddr i).toNat + 28 :=
    fieldAddr_toNat hi (c := 28) (by decide)
  have a : (0x123fed0 : Addr).toNat = 0x123fed0 := rfl
  have b : (0x123fee4 : Addr).toNat = 0x123fee4 := rfl
  dsimp only [inoId,inoMode,inoUid,inoNlink,mkdirHeader,headerRam,ownerRam,identifiedRam]
  refine ⟨?_,?_,?_,?_⟩ <;> simp (disch := first | decide | (unfold Separate; omega)) only [read_back,read_past]
  rfl

theorem MkdirCleared.fields (h : MkdirCleared m i x) (hi : i < 256)
    (names : Frame (nameOutside i) (mkdirHeader x.ram i) n) :
    inoId n i = nextInode m ∧
    inoMode n i = (memLoad m 0x123fed0 64).setWidth 32 ∧
    inoUid n i = memLoad m 0x123fee4 32 ∧ inoNlink n i = 1 := by
  have bounds := inodeAddr_bounds hi
  have head : Inside (nameOutside i) (inodeAddr i) 32 := by
    refine ⟨by omega,by omega,?_⟩
    intro p lo up
    unfold nameOutside Window
    omega
  have saved : Inside (clearOutside i) 0x123fed0 24 := by
    refine ⟨by decide,by decide,?_⟩
    intro p lo up
    simp only [BitVec.reduceToNat] at lo up
    exact ⟨SlotModel.Workspace.input (.inr (.inl ⟨by omega,by omega⟩)),
      by unfold Window; omega,by unfold Window; omega⟩
  have counter : Inside (clearOutside i) 0x4292e0 8 := by
    refine ⟨by decide,by decide,?_⟩
    intro p lo up
    simp only [BitVec.reduceToNat] at lo up
    exact ⟨SlotModel.Workspace.input (.inl ⟨by omega,by omega⟩),
      by unfold Window; omega,by unfold Window; omega⟩
  obtain ⟨id,mode,uid,links⟩ := mkdirHeaderFields x.ram hi
  have a := names.load (n := 64) (head.sub 0 8 (by decide))
  have b := h.frame.load (n := 64) (saved.sub 0 8 (by decide))
  have c : memLoad x.ram 0x123fee4 32 = memLoad m 0x123fee4 32 :=
    h.frame.load (n := 32) (saved.sub 20 4 (by decide))
  rw [BitVec.add_zero] at a b
  exact ⟨a.trans (id.trans (h.frame.load (n := 64) counter)),
    (names.load (n := 32) (head.sub 16 4 (by decide))).trans
      (mode.trans (congrArg (BitVec.setWidth 32) b)),
    (names.load (n := 32) (head.sub 20 4 (by decide))).trans (uid.trans c),
    (names.load (n := 32) (head.sub 28 4 (by decide))).trans links⟩

theorem mkdirStoredArgs (p : Fin 16) (m : Ram) (d : Nat) (bits : Addr) :
    let r := modeRam (uidRam p (parentRam m d)) bits
    nextInode r = nextInode m ∧
      (memLoad r 0x123fed0 64).setWidth 32 = (mkdirMode bits).setWidth 32 ∧
      memLoad r 0x123fee4 32 = callerUid p m := by
  have := field_nat p (off := 700) (by decide)
  have a : (0x123fec8 : Addr).toNat = 0x123fec8 := rfl
  dsimp only [nextInode,modeRam,uidRam,parentRam,callerUid]
  refine ⟨?_,?_,?_⟩ <;> simp (disch := first | decide | (unfold Separate; omega)) only [read_back,read_past]

end Kernel.Proofs.Direct.SlotModel.FsRun.Paths
