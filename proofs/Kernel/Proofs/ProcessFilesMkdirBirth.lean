import Kernel.Proofs.ProcessFilesBirth
import Kernel.Proofs.ProcessFilesMkdirValue
import Kernel.Proofs.ProcessFilesClosePhysical

namespace Kernel.Proofs.Direct.ProcessFiles
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.KernelObjects.Ramfs
open Direct.FsRun.Paths (OtherRecords otherInode)
open SlotModel.FsRun.Paths
open SlotModel.FsRun.Paths.VisitMkdir.Signed (Outcome)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {m n : Ram} {i : Nat} {x u : View} {rs : ProcessRun.Regs}

theorem clearedBirth (h : MkdirCleared m i x) (hi : i < 256) (free : inoId m i = 0)
    (names : Frame (nameOutside i) (mkdirHeader x.ram i) n) : Birth m n := by
  have writes := mkdirWrites hi names
  intro j hj
  by_cases eq : j = i
  · subst j
    exact .inr ⟨free,(h.zeros hi writes).1⟩
  have fr : Frame (OtherRecords i) m n := by
    refine (h.frame.mono ?_).trans (writes.mono ?_)
    · intro p hp
      refine ⟨FsRun.Records.input hp.1,?_,hp.2.1⟩
      have lo := hp.1.2
      unfold Window
      omega
    · intro p hp
      unfold OtherRecords Window at hp
      unfold mkdirUntouched Window
      omega
  exact .inl fun c bits range =>
    (fr.load (n := bits) ((otherInode hi hj eq).sub c (bits/8) (by omega))).symm

theorem scratchTable (fr : Frame (fun p => Inputs p ∧ ¬ pathScratch p) m n) :
    Frame (Window 0x222ae0 0x206800) m n := by
  refine fr.mono fun p hp => ⟨inodeInput hp,?_⟩
  unfold Window at hp
  unfold pathScratch Window
  omega

theorem mkdirBirth {p : Fin 16} (out : Outcome p rs m u) : Birth m u.ram := by
  obtain ⟨_,_,_,_,_,_,hr,v,rel,ret⟩ := out
  refine Birth.after (n := v.ram) ?_ (rel.mem.mono fun _ hp => inodeInput hp)
  rcases ret with ⟨_,_,back⟩ | ⟨_,failed | made⟩
  · rw [back.ram]
    exact .frame (scratchTable hr.frame)
  · obtain ⟨_,_,prep,back,_⟩ := failed
    rw [back.ram]
    exact .frame (scratchTable prep.scratch)
  obtain ⟨_,_,_,_,prep,_,_,hi,free,_,clear,names,back⟩ := made
  rw [back.ram]
  exact (clearedBirth clear hi free (names.frame hi)).before (scratchTable prep.scratch)

end Kernel.Proofs.Direct.ProcessFiles
