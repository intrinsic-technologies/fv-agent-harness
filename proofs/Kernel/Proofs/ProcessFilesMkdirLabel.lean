import Kernel.Proofs.ProcessFilesMkdir
import Kernel.Proofs.ProcessFilesMkdirNameRun
import Kernel.Proofs.ProcessFilesMkdirScan
import Kernel.Proofs.ProcessFilesOpenEffectCopySpec
import Kernel.Proofs.ProcessFilesPaths

namespace Kernel.Proofs.Direct.ProcessFiles
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees.ProcessView.Files
open Kernel.Proofs.KernelObjects.Ramfs
open SlotModel.FsRun.Paths
open SlotModel.FsRun.Paths.VisitMkdir.Signed (CreatedFrom)
open SlotModel.FsRun.SysOpen.Effect (Copied CopySemantics)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 700000

variable {m n : Ram} {p j : Nat} {z x : View} {a : Fin 16} {rs : ProcessRun.Regs}
  {label : List UInt8}

theorem mkdirCopied (run : NameRun p j m n) : Copied p j m n := by
  induction run with
  | limit => exact .stop (by decide) (.inl rfl)
  | nul hj nul => exact .stop (Nat.le_of_lt hj) (.inr nul)
  | write hj ne _ ih => exact .step hj ne ih

theorem mkdirLabel (copy : CopySemantics) (hi : p < 256)
    (source : CreatedFrom a rs z m) (clear : MkdirCleared m p x)
    (names : NameRun p 0 (mkdirHeader x.ram p) n)
    (src : ProcessPath.Name z.ram 0x629400 label) : nameAt n ⟨p,hi⟩ label := by
  have bounds := inodeAddr_bounds hi
  have prepared : Frame (Window 0x629400 61) z.ram m := by
    obtain ⟨d,_,_,_,_,_,rfl⟩ := source
    unfold modeRam uidRam parentRam
    refine Frame.afterWrite _ _ _ (Frame.afterWrite _ _ _ (Frame.afterWrite _ _ _
      (.refl _) (by decide) ?_) (by decide) ?_) (by decide) ?_
    all_goals
      intro q hq lo high
      simp only [BitVec.reduceToNat] at lo high
      unfold Window at hq
      omega
  have head : Frame (mkdirUntouched p) x.ram (mkdirHeader x.ram p) :=
    mkdirWrites hi (.refl _)
  have fr : Frame (Window 0x629400 61) z.ram (mkdirHeader x.ram p) := by
    refine prepared.trans ((clear.frame.mono ?_).trans (head.mono ?_))
    · intro q hq
      unfold Window at hq
      exact ⟨SlotModel.Workspace.input (.inl ⟨by omega,by omega⟩),
        by unfold Window; omega,by unfold Window; omega⟩
    · intro q hq
      unfold Window at hq
      unfold mkdirUntouched Window
      omega
  have buf : Inside (Window 0x629400 61) 0x629400 61 :=
    ⟨by decide,by decide,fun _ lo high => ⟨lo,high⟩⟩
  have bound := src.bound
  exact copy hi (mkdirCopied names) ⟨src.nonempty,src.bound,src.clean,
    fun j hj => (fr.load (n := 8) (buf.sub j 1 (by omega))).trans (src.bytes j hj),
    (fr.load (n := 8) (buf.sub label.length 1 (by omega))).trans src.nul⟩

theorem mkdirUp (hi : p < 256) (source : CreatedFrom a rs z m) (clear : MkdirCleared m p x)
    (names : Frame (nameOutside p) (mkdirHeader x.ram p) n) :
    parent n ⟨p,hi⟩ = (memLoad z.ram 0x123fedc 32).toNat := by
  rw [parent_read]
  change (inoParent n p).toNat = _
  rw [clear.parent hi names]
  change parentWord m = _
  obtain ⟨d,hd,dir,_,_,_,rfl⟩ := source
  rw [parentWord.prepare a z.ram _ hd,dir,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]

theorem mkdirCounter (m : Ram) (hi : p < 256) :
    nextInode (mkdirHeader m p) = nextInode m + 1 := by
  have bounds := inodeAddr_bounds hi
  have count : (0x4292e0 : Addr).toNat = 0x4292e0 := rfl
  have mode : (inodeAddr p + 16).toNat = (inodeAddr p).toNat + 16 :=
    fieldAddr_toNat hi (c := 16) (by decide)
  have uid : (inodeAddr p + 20).toNat = (inodeAddr p).toNat + 20 :=
    fieldAddr_toNat hi (c := 20) (by decide)
  have dir : (inodeAddr p + 24).toNat = (inodeAddr p).toNat + 24 :=
    fieldAddr_toNat hi (c := 24) (by decide)
  have link : (inodeAddr p + 28).toNat = (inodeAddr p).toNat + 28 :=
    fieldAddr_toNat hi (c := 28) (by decide)
  dsimp only [nextInode,mkdirHeader,headerRam,ownerRam,identifiedRam]
  simp (disch := first | decide | (unfold Separate; omega)) only [read_back,read_past]

theorem mkdirNext (hi : p < 256) (source : CreatedFrom a rs z m) (clear : MkdirCleared m p x)
    (names : Frame (nameOutside p) (mkdirHeader x.ram p) n) :
    nextInode n ≠ 0 := by
  have bounds := inodeAddr_bounds hi
  have after : Inside (nameOutside p) 0x4292e0 8 := by
    refine ⟨by decide,by decide,?_⟩
    intro q lo high
    simp only [BitVec.reduceToNat] at lo high
    unfold nameOutside Window
    omega
  have before : Inside (clearOutside p) 0x4292e0 8 := by
    refine ⟨by decide,by decide,?_⟩
    intro q lo high
    simp only [BitVec.reduceToNat] at lo high
    exact ⟨SlotModel.Workspace.input (.inl ⟨by omega,by omega⟩),
      by unfold Window; omega,by unfold Window; omega⟩
  have old : nextInode x.ram = nextInode m := clear.frame.load (n := 64) before
  have written : nextInode n = nextInode (mkdirHeader x.ram p) := names.load (n := 64) after
  have space : nextInode m ≠ 0xffffffffffffffff := by
    obtain ⟨d,_,_,_,_,room,rfl⟩ := source
    unfold nextInode modeRam
    rw [read_past _ _ _ _ _ (by decide)]
    exact room
  rw [written,mkdirCounter _ hi,old]
  suffices ∀ v : Addr, v ≠ 0xffffffffffffffff → v + 1 ≠ 0 from this _ space
  intro v
  bv_kernel

end Kernel.Proofs.Direct.ProcessFiles
