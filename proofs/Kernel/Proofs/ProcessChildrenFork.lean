import Kernel.Proofs.ProcessChildrenFrame

namespace Kernel.Proofs.Direct.ProcessFiles
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open ProcessView
open FsRecovery (entry_number descriptor_reads entry_flag kernel_flag_iff)
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 8192

theorem Copyable.forkEntry {m n : Ram} {p c : Fin 16} (h : Copyable m)
    (others : ∀ (q : Fin 16) (fd : Fin 32), q ≠ c →
      ramReadU32 n (Transport.fdAddr link q fd) = ramReadU32 m (Transport.fdAddr link q fd))
    (copied : ∀ fd, FsRun.number n c fd ≠ 0 →
      ramReadU32 n (Transport.fdAddr link c fd) = ramReadU32 m (Transport.fdAddr link p fd) ∧
      ¬ FsRun.marked (ramReadU32 m (Transport.fdAddr link p fd)))
    (files : ∀ r, r ≠ 0 → r ≤ 128 → FsRun.fileKind n r = FsRun.fileKind m r ∧
      FsRun.object n r = FsRun.object m r) : Copyable n := by
  intro q d o slot kind
  by_cases eq : q = c
  · subst q
    have idx : FsRun.number n c d = o.val + 1 := (entry_number _ _ _).symm.trans slot
    obtain ⟨same,clean⟩ := copied d (by rw [idx]; exact Nat.succ_ne_zero _)
    rw [entry_flag]
    apply Classical.byContradiction
    intro bad
    exact clean (by rw [← same]; exact (kernel_flag_iff n c d).mpr bad)
  have word : FsRecovery.entry n q d = FsRecovery.entry m q d := by
    unfold FsRecovery.entry
    rw [(descriptor_reads _ _ _).2,(descriptor_reads _ _ _).2,others q d eq]
  have tag := (files (o.val + 1) (by omega) (by omega)).1
  unfold FsRun.fileKind at tag
  rw [Nat.add_sub_cancel] at tag
  rw [UInt32.toNat_inj.mp tag] at kind
  rw [word] at slot ⊢
  exact h q d o slot kind

end Kernel.Proofs.Direct.ProcessFiles
