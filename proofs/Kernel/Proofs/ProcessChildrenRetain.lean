import Kernel.Proofs.ProcessChildrenFrame
import Kernel.Proofs.SysCallDup2Channels

namespace Kernel.Proofs.Direct.ProcessFiles
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World Kernel.Spec.Guarantees
open ProcessView
open FsRecovery (entry_number descriptor_reads entry_flag kernel_flag_iff)
open SlotModel.FsRecovery.Close (Retains Survivors)
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 8192

variable {m n : Ram} {w : InitialWorld}

theorem Copyable.survivors (h : Copyable m) (rt : FsRun.RuntimeTables w n)
    (files : Survivors m n)
    (source : ∀ p d, FsRun.number n p d ≠ 0 →
      ∃ f, FsRun.number n p d = FsRun.number m p f ∧
        (FsRun.marked (ramReadU32 n (Transport.fdAddr link p d)) →
          FsRun.marked (ramReadU32 m (Transport.fdAddr link p f)))) :
    Copyable n := by
  intro p d o slot kind
  have idx : FsRun.number n p d = o.val + 1 := (entry_number _ _ _).symm.trans slot
  have nz : FsRun.number n p d ≠ 0 := by rw [idx]; exact Nat.succ_ne_zero _
  obtain ⟨f,num,marker⟩ := source p d nz
  have types := (SlotModel.FsRun.Dup2.describe files rt nz).1
  rw [idx,FsRun.fileKind,FsRun.fileKind,Nat.add_sub_cancel] at types
  have eq := UInt32.toNat_inj.mp types
  have unmarked := h p f o ((entry_number _ _ _).trans (num.symm.trans idx)) (by rw [eq]; exact kind)
  rw [entry_flag] at unmarked ⊢
  exact Classical.byContradiction fun bad =>
    (kernel_flag_iff m p f).mp (marker ((kernel_flag_iff n p d).mpr bad)) unmarked

theorem Copyable.retains (h : Copyable m) (rt : FsRun.RuntimeTables w n) (keep : Retains m n) :
    Copyable n := by
  apply h.survivors rt keep.files
  intro p d nz
  obtain ⟨num,word⟩ := keep.slot p d nz
  exact ⟨d,congrArg UInt16.toNat num,fun flag => by rw [← word]; exact flag⟩

end Kernel.Proofs.Direct.ProcessFiles
