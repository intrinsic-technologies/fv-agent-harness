import Kernel.Proofs.ChildKeep
import Kernel.Proofs.FsRunRecords

namespace Kernel.Proofs.Direct.ChildKeep
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World Kernel.Spec.Execution
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.SlotModel
set_option autoImplicit false
set_option maxRecDepth 8192

variable {a : Addr} {p q : Fin 16} {r : Nat} {m n : Ram} {w : InitialWorld}
  {K : Addr → Prop}

theorem AllRows.bounds (h : AllRows a) : 0x21296c ≤ a.toNat ∧ a.toNat < 0x222ae0 := by
  obtain ⟨q,h⟩ := h
  have := q.isLt
  unfold ChildRow.Body Window at h
  omega

theorem AllRows.files (h : AllRows a) : Registry.fileBytes a := by
  have := h.bounds
  exact .inr ⟨by omega,by omega⟩

theorem AllRows.records (h : AllRows a) : FsRun.Records a := by
  have := h.bounds
  unfold FsRun.Records
  omega

theorem AllRows.park (h : AllRows a) : ParkKeep a := .inr h

theorem AllRows.phys (h : AllRows a) : PhysKeep a := .inr h

theorem ParkKeep.phys (h : ParkKeep a) : PhysKeep a := h.imp_left SysTransition.ParkKeep.phys

theorem AllRows.slot (h : AllRows a) : StackCopy.PhysKeep a := .inl (.inl (.inr h.files))

theorem PhysKeep.slot (h : PhysKeep a) : StackCopy.PhysKeep a :=
  h.elim SysTransition.PhysKeep.slot AllRows.slot

theorem PhysKeep.kstack (h : PhysKeep a) : ¬ StackCopy.KStack a :=
  fun hs => StackCopy.PhysKeep.stack_off hs h.slot

theorem ParkKeep.kstack (h : ParkKeep a) : ¬ StackCopy.KStack a := h.phys.kstack

theorem AllRows.kstack (h : AllRows a) : ¬ StackCopy.KStack a := h.phys.kstack

theorem AllRows.frame (fr : Frame AllRows m n) (p : Fin 16) : Frame (ChildRow.Body p) m n :=
  fr.mono fun _ hp => ⟨p,hp⟩

theorem ParkKeep.rows (fr : Frame ParkKeep m n) : Frame AllRows m n :=
  fr.mono fun _ hp => hp.park

theorem ParkKeep.frame (fr : Frame ParkKeep m n) (p : Fin 16) : Frame (ChildRow.Body p) m n :=
  AllRows.frame (ParkKeep.rows fr) p

theorem ExceptRow.row (keep : K a) (ne : q.val ≠ r) (h : ChildRow.Body q a) :
    ExceptRow K r a := by
  refine ⟨keep,?_⟩
  rintro ⟨q',eq,h'⟩
  unfold ChildRow.Body Window at h h'
  omega

theorem ParkKeepExcept.row (ne : q.val ≠ r) (h : ChildRow.Body q a) : ParkKeepExcept r a :=
  ExceptRow.row (K := ParkKeep) (.inr ⟨q,h⟩) ne h

theorem ParkKeepExcept.frame (fr : Frame (ParkKeepExcept r) m n) (ne : q.val ≠ r) :
    Frame (ChildRow.Body q) m n :=
  fr.mono fun _ h => ParkKeepExcept.row ne h

theorem PhysKeep.bounds (h : PhysKeep a) : 0x20c3c0 ≤ a.toNat ∧ a.toNat < 0x62a9e2 := by
  rcases h with h | h
  · exact h.bounds
  have := h.bounds
  omega

theorem ParkKeep.bounds (h : ParkKeep a) : 0x20c3c0 ≤ a.toNat ∧ a.toNat < 0x62a9dc := by
  rcases h with h | h
  · exact h.bounds
  have := h.bounds
  omega

theorem PhysKeep.nmi (h : PhysKeep a) : ¬ NmiFrameBytes awsInterruptProfile a := by
  have := h.bounds
  rw [InterruptFrame.inside]
  omega

theorem ParkKeep.nmi (h : ParkKeep a) : ¬ NmiFrameBytes awsInterruptProfile a := h.phys.nmi

theorem PhysKeep.nic (hw : valid w) (h : PhysKeep a) : ¬ NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w a := by
  have := h.bounds
  unfold NicMemory
  rw [nic_addr hw]
  change ¬ ((0x1600000 ≤ a.toNat ∧ a.toNat < 0x1a00000) ∨
    (0xa8000000 ≤ a.toNat ∧ a.toNat < 0xa8002000))
  omega

end Kernel.Proofs.Direct.ChildKeep
