import Kernel.Proofs.FamilyPathsMkdirEffects
import Kernel.Proofs.FamilyPathsReturn

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Paths
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.Direct.ProcessRun (Regs)
open Kernel.Proofs.Direct.FsRun (Records records_of_files)
open Kernel.Proofs.Direct.RunGuardCold.Fresh (BodyKeep)
open Kernel.Proofs.KernelObjects.Ramfs (inoId inodeAddr_bounds)
open Kernel.Proofs.Registry.PC
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {m n : Ram} {rs : Regs} {i : Nat} {x : View}

theorem MkdirCleared.effect (h : MkdirCleared m i x)
    (pos : 0 < i) (hi : i < 256) (free : inoId m i = 0)
    (par : ((memLoad m 0x123fec8 64).setWidth 32).toNat < 256)
    (names : Frame (nameOutside i) (mkdirHeader x.ram i) n) :
    PathEffect m n := by
  have bounds := inodeAddr_bounds hi
  have writes := mkdirWrites hi names
  have off : Frame (fun p => clearOutside i p ∧ mkdirUntouched i p) m n :=
    (h.frame.mono fun _ hp => hp.1).trans (writes.mono fun _ hp => hp.2)
  refine ⟨off.mono ?_,off.mono ?_,fun old => (h.tables old pos hi free par names).1⟩
  · intro p hp
    obtain ⟨input,keep⟩ := hp
    unfold BodyKeep BootPT.area at keep
    unfold clearOutside mkdirUntouched Window
    exact ⟨⟨input,by omega,by omega⟩,by omega⟩
  · intro p hp
    have limits := Registry.file_bounds hp
    have input := Records.input (records_of_files hp)
    unfold clearOutside mkdirUntouched Window
    exact ⟨⟨input,by omega,by omega⟩,by omega⟩

end Kernel.Proofs.Direct.SlotModel.FsRun.Paths
