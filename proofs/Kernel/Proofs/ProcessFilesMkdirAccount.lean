import Kernel.Proofs.ProcessFilesMkdirPreserve
import Kernel.Proofs.RunGuardFreshReadEntry

namespace Kernel.Proofs.Direct.ProcessFiles
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.Checked.Execution
open Kernel.Proofs.KernelObjects.Ramfs
open SlotModel.FsRun.Paths
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 650000

theorem mkdirRecords {m n : Ram} (fr : Frame (fun p => Inputs p ∧ ¬ pathScratch p) m n) :
    Frame FsRun.Records m n := by
  refine fr.mono ?_
  intro q hq
  refine ⟨hq.input,?_⟩
  unfold FsRun.Records at hq
  unfold pathScratch Window
  omega

namespace Regular

theorem mkdirNoRefs {m n : Ram} {i : Nat} {x : View} (hi : i < 256)
    (clear : MkdirCleared m i x) (names : Frame (nameOutside i) (mkdirHeader x.ram i) n) :
    inoRefs n i = 0 := by
  have bounds := inodeAddr_bounds hi
  have refsAddr : (inodeAddr i + 32).toNat = (inodeAddr i).toNat + 32 :=
    fieldAddr_toNat hi (c := 32) (by decide)
  have inside : Inside (nameOutside i) (inodeAddr i + 32) 4 := by
    refine ⟨by omega,by omega,?_⟩
    intro p lo up
    unfold nameOutside Window
    omega
  have mode : (inodeAddr i + 16).toNat = (inodeAddr i).toNat + 16 :=
    fieldAddr_toNat hi (c := 16) (by decide)
  have uid : (inodeAddr i + 20).toNat = (inodeAddr i).toNat + 20 :=
    fieldAddr_toNat hi (c := 20) (by decide)
  have dir : (inodeAddr i + 24).toNat = (inodeAddr i).toNat + 24 :=
    fieldAddr_toNat hi (c := 24) (by decide)
  have link : (inodeAddr i + 28).toNat = (inodeAddr i).toNat + 28 :=
    fieldAddr_toNat hi (c := 28) (by decide)
  have count : (0x4292e0 : Addr).toNat = 0x4292e0 := rfl
  unfold inoRefs
  refine (names.load (n := 32) inside).trans ?_
  dsimp only [mkdirHeader,headerRam,ownerRam,identifiedRam]
  simp (disch := first | decide | (unfold Separate; omega)) only [read_past]
  exact clear.zeroWord hi (by decide) (by omega) (by omega)

end Regular
end Kernel.Proofs.Direct.ProcessFiles
