import Kernel.Proofs.ProcessFilesKeep
import Kernel.Proofs.ProcessFilesFrame
import Kernel.Proofs.LoaderSpanRelocate

namespace Kernel.Proofs.Direct.ProcessFiles
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open ProcessView ProcessView.Files
open Kernel.Proofs.KernelObjects.Ramfs
set_option autoImplicit false
set_option maxHeartbeats 450000

variable {m n : Ram} {x y : PlatformState} {o : Description} {u : Inode} {fd : Nat}

theorem FileKeep.nodes (i : Nat) (hi : i < 256) :
    Inside FileKeep (inodeAddr i) 8296 := by
  unfold Inside
  rw [inodeAddr_toNat hi]
  refine ⟨by omega,by omega,?_⟩
  intro p lo high
  exact .inl ⟨by omega,by omega⟩

theorem FileKeep.headers (fr : Frame FileKeep m n) : MetaAgree m n where
  ino i hi c bits bound := (fr.load ((nodes i hi).sub c (bits / 8) bound)).symm
  blk i j hi hj := by
    have area := (nodes i hi).sub (104 + 4 * j) 4 (by omega)
    have same := fr.load (n := 32) area
    unfold inodeAddr at same
    rw [← BitVec.ofNat_add,← Nat.add_assoc] at same
    exact same.symm

theorem FileKeep.cell (f : Fin 32) : Inside FileKeep (Transport.fdAddr link 1 f) 2 := by
  unfold Inside
  rw [FsRecovery.descriptor_nat,show (1 : Fin 16).val = 1 from rfl]
  refine ⟨by omega,by omega,?_⟩
  intro p lo hi
  exact .inr (.inr ⟨by omega,by omega⟩)

theorem FileKeep.description (o : Description) :
    Inside FileKeep (Transport.openFileAddr link o.val) 12 := by
  unfold Inside
  rw [FsRun.file_nat o.isLt]
  exact ⟨by omega,by omega,fun _ lo hi => .inr (.inl ⟨o,lo,hi⟩)⟩

theorem FileKeep.index (fr : Frame FileKeep m n) (f : Fin 32) :
    ramReadU16 n (Transport.fdAddr link 1 f) = ramReadU16 m (Transport.fdAddr link 1 f) := by
  let a := Transport.fdAddr link 1 f
  have byte (j : Nat) (hj : j < 2) :
      ramReadByte n (a + BitVec.ofNat 64 j) = ramReadByte m (a + BitVec.ofNat 64 j) :=
    congrArg (fun v : Option UInt8 => v.getD 0) (fr _ ((cell f).byte j hj))
  have z := byte 0 (by decide)
  rw [BitVec.add_zero] at z
  change ramReadU16 n a = ramReadU16 m a
  unfold ramReadU16
  rw [z,show ramReadByte n (a+1) = ramReadByte m (a+1) from byte 1 (by decide)]

theorem FileKeep.file (fr : Frame FileKeep x.cpu.external y.cpu.external)
    (held : File x 1 fd o u) : File y 1 fd o u := by
  obtain ⟨⟨f,eq,idx,refs⟩,kind,obj⟩ := held
  have slot := description o
  have r := LoaderSpan.word32 fr (Transport.openFileAddr link o.val) (fun j h => slot.byte j (by omega))
  have k := LoaderSpan.word32 fr _ ((slot.sub 4 4 (by decide)).byte)
  have p := LoaderSpan.word32 fr _ ((slot.sub 8 4 (by decide)).byte)
  exact ⟨⟨f,eq,(congrArg UInt16.toNat (index fr f)).trans idx,
    fun zero => refs (r.symm.trans zero)⟩,k.symm ▸ kind,(congrArg UInt32.toNat p).trans obj⟩

theorem FileKeep.transfer (fr : Frame FileKeep x.cpu.external y.cpu.external)
    (held : File x 1 fd o u) :
    File y 1 fd o u ∧ generation y.cpu.external u = generation x.cpu.external u := by
  refine ⟨file fr held,?_⟩
  rw [generation_read,generation_read,(headers fr).id u.isLt]

end Kernel.Proofs.Direct.ProcessFiles
