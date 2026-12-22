import Kernel.Proofs.ProcessFileRegularResult
import Kernel.Proofs.ProcessFileRegularOccupied
import Kernel.Proofs.ProcessFileRegularFrame
import Kernel.Proofs.ProcessFilesSurvive
import Kernel.Proofs.FsRecoveryCloseFrame
import Kernel.Proofs.ProcessFilesDupPhysical

namespace Kernel.Proofs.Direct.ProcessFiles.Regular
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open Kernel.Proofs.Checked.Execution
open Kernel.Proofs.KernelObjects.Ramfs
open SlotModel.SysSeek (ReadByte onReads rowRead)
open SlotModel.DwordCompare.Write (position)
open SlotModel.FsRecovery.Close (Room Survivors)
open SlotModel.FsRun.Dup2 (toDup2Entry room96)
open ProcessView.Files (Description)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

variable {m n a b : Ram} {i : Fin 16} {stack : Addr} {depth : Nat}

theorem fixedPosition (room : Room stack depth)
    (fr : Frame (SlotModel.FsRecovery.Close.Fixed i stack depth) m n)
    (k : Description) : position n k = position m k := by
  have base : (ofileAddr k.val).toNat = 0x211d60 + 24*k.val := FsRun.file_nat k.isLt
  unfold position
  unfold Room at room
  apply fr.load (n := 64)
  refine Inside.plus (a := ofileAddr k.val) (k := 16) (by omega) (by omega) ?_
  intro p lo hi
  refine ⟨.inl (by omega),.inr (by omega),?_,.inl (by omega),fun _ => .inl (by omega)⟩
  intro other
  by_cases before : k.val < other.val
  · exact .inl (by omega)
  exact .inr (by omega)

theorem survivorsOfReads (fr : Frame ReadByte m n) : Survivors m n := by
  have low : Frame FsRun.TableBytes m n := fr.mono fun _ h => .inl h
  intro k live
  rw [FsRun.TableBytes.ofile low] at live ⊢
  exact ⟨live,rfl,rfl⟩

end Kernel.Proofs.Direct.ProcessFiles.Regular
