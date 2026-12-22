import Kernel.Proofs.ServiceNoFileFrame
import Kernel.Proofs.FsSyscallOpenChannels

namespace Kernel.Proofs.Direct.ServiceNoFile
open X86.Machine Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.KernelObjects.FdPipe (openFile slotNumber)
open SlotModel.FsRun.SysOpen (OpenChan chanSame slotKeptN slotChan rowKept rowChan)
open SlotModel.FsRecovery.Close (file_fields)
open FsRun (Balanced active_refs slot_read)
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

theorem Safe.openChan {m n : Ram} {p : Fin 16} (h : Safe m)
    (bal : Balanced m) (made : OpenChan p m n)
    (ne : ∀ q : Fin 16, q.val < 3 → q ≠ 1 → q ≠ p) : Safe n := by
  rcases made with same | ⟨d,j,mk⟩
  · exact h.frame (chanSame same)
  intro q small other f o idx
  have qp : q.val ≠ p.val := fun eq => ne q small other (Fin.ext eq)
  have old : slotNumber m q f = o.val + 1 := by
    have same : slotNumber n q f = slotNumber m q f := by
      apply slotKeptN mk.frame
      intro r lo hi
      refine ⟨slotChan f r lo hi,?_,?_⟩ <;> unfold Window <;> omega
    rw [← same,slot_read]
    exact idx
  have used := active_refs bal old
  have diff : o.val ≠ j.val := by
    intro eq
    have oe : o = j := Fin.ext eq
    rw [oe] at used
    exact used mk.free
  have row : openFile n o = openFile m o := by
    apply rowKept mk.frame
    intro r lo hi
    refine ⟨rowChan o r lo hi,?_,?_⟩ <;> unfold Window <;> omega
  rw [← (file_fields n o (idx := o.val + 1) rfl).1,row,
    (file_fields m o (idx := o.val + 1) rfl).1]
  rw [slot_read] at old
  exact h q small other f o old

end Kernel.Proofs.Direct.ServiceNoFile
