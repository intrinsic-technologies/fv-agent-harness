import Kernel.Proofs.ProcessFileBytesIntervals
import Kernel.Proofs.ProcessFileBytesResult
import Kernel.Proofs.ProcessFilesWriteLeafValue

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFileBytes
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open ProcessView (Call nr Slot)
open ProcessView.Files (File Applied Inode Description size generation)
open SlotModel.DwordCompare.Write (filePos fileIndex)
open SlotModel.SysSeek (ReadByte)
open ProcessFiles (file_frame object_at rowMeta generation_read)
open ProcessFiles.WriteLeaf (base baseAt)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 700000

variable {s : TraceStates} {j k t : Nat} {i : Slot} {o : Description} {u : Inode}

theorem publication (issue : Call pin s i j) (num : nr s j ∈ [1,3])
    (held : File (s j) i (s j).cpu.GPR[7].toNat o u) (app : Applied s j t)
    (before : Backward s j k) (le : k ≤ t)
    (records : Frame ReadByte (s j).cpu.external (s k).cpu.external)
    (extent : ∀ a : Inode,
      generation (s k).cpu.external a = generation (s t).cpu.external a ∧
      size (s t).cpu.external a =
        if a.val = fileIndex (view (s k)) o ∧ 0 < (s t).cpu.GPR[0].toInt then
          max (size (s k).cpu.external a)
            ((filePos (s k).cpu.external o).toNat + (s t).cpu.GPR[0].toNat)
        else size (s k).cpu.external a)
    (untouched : ∀ a p, p < size (s k).cpu.external a →
      ¬ (a.val = fileIndex (view (s k)) o ∧ 0 < (s t).cpu.GPR[0].toInt ∧
        (filePos (s k).cpu.external o).toNat ≤ p ∧
        p < (filePos (s k).cpu.external o).toNat + (s t).cpu.GPR[0].toNat) →
      Stable s k t a p) : Published s j t := by
  have idx : fileIndex (view (s k)) o = u.val :=
    object_at (file_frame (y := s k) (records.mono fun _ hp => .inl hp) held)
  have off : (filePos (s k).cpu.external o).toNat = start (s j) o u := by
    rw [baseAt records held]
    unfold base start
    by_cases flag : ProcessView.Files.flags (s j).cpu.external o &&& 0x400 = 0 <;> simp [flag]
  have headers := rowMeta records
  refine ⟨app,?_⟩
  intro a p live
  obtain ⟨tag,len⟩ := extent a
  refine ⟨?_,?_⟩
  · rw [← tag,generation_read,generation_read,headers.id a.isLt]
  intro miss
  have avoid (same : a.val = fileIndex (view (s k)) o)
      (pos : 0 < (s t).cpu.GPR[0].toInt) : ¬ Range (s j) (s t) o a p := by
    have eq : a = u := Fin.ext (same.trans idx)
    exact fun hit => miss i o ⟨issue,num,app,pos,eq.symm ▸ held,hit⟩
  have old : p < size (s k).cpu.external a := by
    rw [len] at live
    split at live
    · rename_i wrote
      have no := avoid wrote.1 wrote.2
      have eq : a = u := Fin.ext (wrote.1.trans idx)
      have same : size (s j).cpu.external a = size (s k).cpu.external a := by
        rw [ProcessFiles.size_read,ProcessFiles.size_read,headers.size a.isLt]
      change ¬ ((start (s j) o a ≤ p ∧ p - start (s j) o a < (s t).cpu.GPR[0].toNat) ∨
        (size (s j).cpu.external a ≤ p ∧ p < start (s j) o a)) at no
      rw [same] at no
      rw [← eq] at off
      rw [off] at live
      omega
    exact live
  apply (before a p old).trans _ le
  apply untouched a p old
  rintro ⟨same,pos,lo,hi⟩
  have eq : a = u := Fin.ext (same.trans idx)
  apply avoid same pos
  left
  rw [eq,← off]
  exact ⟨lo,by omega⟩

end Kernel.Proofs.Direct.ProcessFileBytes
