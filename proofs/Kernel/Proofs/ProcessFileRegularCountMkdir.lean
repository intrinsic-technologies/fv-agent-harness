import Kernel.Proofs.ProcessFileRegularCountFrame
import Kernel.Proofs.ProcessFilePoolInode
import Kernel.Proofs.FsRecoveryClear
import Kernel.Proofs.ProcessFilesMkdirAccount

namespace Kernel.Proofs.Direct.ProcessFiles.Regular.Holders
open X86 X86.Machine X86Proofs X86Proofs.Refine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Proofs.KernelObjects.Ramfs
open Kernel.Proofs.KernelObjects.FdPipe (openFile)
open ProcessView.Files (Description Inode)
open Direct.ProcessRun (field_nat)
open SlotModel.ProcessRun (cwd)
open SlotModel.FsRecovery.Close (ObjectArea same_file)
open ProcessFilePool.Accounting (Same)
open Direct.FsRun.Paths (OtherRecords otherInode)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000

theorem createdEmpty {m n : Ram} {i : Nat} (pos : 0 < i) (bound : i < 256)
    (free : inoId m i = 0) (fr : Frame (OtherRecords i) m n)
    (refs : inoRefs n i = 0) (old : account m) : account n := by
  have base := inodeAddr_bounds bound
  have low : Frame (fun p => 0x20d210 ≤ p.toNat ∧ p.toNat < 0x222ae0) m n := by
    apply fr.mono
    intro p hp
    unfold OtherRecords FsRun.Records Window
    omega
  have obj : Frame ObjectArea m n := low.mono fun _ hp => ⟨by have := hp.1; omega,hp.2⟩
  have dirs (v : Fin 16) : cwd n v = cwd m v := by
    unfold cwd
    apply low.load
    unfold Inside
    rw [field_nat v (by decide)]
    exact ⟨by omega,by omega,fun _ _ _ => ⟨by omega,by omega⟩⟩
  have states (v : Fin 16) : active n v ↔ active m v := by
    have eq : SlotModel.Schedule.stateWord n v = SlotModel.Schedule.stateWord m v := by
      unfold SlotModel.Schedule.stateWord
      apply low.load
      unfold Inside
      rw [field_nat v (by decide)]
      exact ⟨by omega,by omega,fun _ _ _ => ⟨by omega,by omega⟩⟩
    unfold active
    rw [eq]
  have other {j : Nat} (hj : j < 256) (ne : j ≠ i) : Same m n j := by
    have area := otherInode bound hj ne
    exact Same.slot hj (fr.mono fun p hp => area.2.2 p hp.1 hp.2)
  refine ⟨fun z => old.1 ((other (j := 0) (by decide) (by omega)).2.symm.trans z),?_⟩
  intro u high
  have rows := sameDescriptions (m := m) (r := n) (fun k => by
    rw [same_file obj k]
    exact ⟨Iff.rfl,rfl,rfl⟩) u
  have total : count n u = count m u := by
    unfold count
    rw [rows,sameDirs states dirs u]
  rw [total]
  by_cases eq : u.val = i
  · have zero : count m u = 0 := by
      have none : ¬ 0 < count m u := fun h => (old.2 u high).2 h (by rw [eq,free])
      omega
    rw [zero,eq,refs]
    exact ⟨fun _ => rfl,fun h => absurd h (by decide)⟩
  obtain ⟨ref,id⟩ := other u.isLt eq
  rw [ref,id]
  exact old.2 u high

end Kernel.Proofs.Direct.ProcessFiles.Regular.Holders
