import Kernel.Proofs.FsRecoveryForkRefs
import Kernel.Proofs.KernelTables.RuntimeFdForkTables
import Kernel.Proofs.KernelTables.RuntimeFdPutTables

namespace Kernel.Proofs.Direct.FsRecovery
open X86.Machine X86Proofs
open Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Transport
open FsRun Kernel.Proofs.KernelObjects.FdPipe

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

variable {m : Ram} {p c : Fin 16} {d : Fin 32}

theorem slot_number (m : Ram) (p : Fin 16) (d : Fin 32) :
    slotNumber m p d = number (entry m p d) := by
  rw [Linked.slotNumber_eq]
  have addr : Linked.slotField p d = fdAddr lm p d :=
    (ForkTables.slot_field_addr p d).trans (descriptor_addr p d).symm
  rw [addr, (descriptor_reads _ _ _).1, entry_number]
  rfl

theorem bounded_of_tables (tables : FdTables m) (p : Fin 16) : Bounded m p := by
  intro d
  rw [← slot_number]
  exact tables.slots p d

theorem linked_ref (n : Nat) : Linked.fileField n 0 = openFileAddr lm n := by
  unfold Linked.fileField
  rw [ForkTables.file_field_addr]
  exact BitVec.add_zero (ofileAddr n)

theorem file_refs (m : Ram) (j : Fin 128) :
    (openFile m j).refs = (ramReadU32 m (openFileAddr lm j.val)).toNat := by
  rw [Linked.openFile_eq]
  simp only [linked_ref, reference_count]

theorem forkStep_tables (bal : Balanced m) (c : Fin 16) (h : number (entry m p d) ≤ 128) :
    PreservesTables m (forkStep m p c d) := by
  let v := inherited (entry m p d)
  have valid : number v ≤ 128 := inherited_bound h
  have slot : PreservesTables m (memStore m (fdAddr lm c d) v) := by
    rw [descriptor_addr]
    exact ForkTables.store_slot_preserves m c d v valid
  apply Linked.PreservesTables.trans slot
  change PreservesTables _ (bump (memStore m (fdAddr lm c d) v) (number v))
  unfold bump
  split
  · exact Linked.PreservesTables.refl _
  next nonzero =>
    let j : Fin 128 := ⟨number v - 1, by omega⟩
    have pointsTo : (ramReadU16 m (fdAddr lm p d)).toNat = j.val + 1 := by
      rw [← entry_number]
      have copied : v = entry m p d := by
        unfold v inherited at nonzero ⊢
        split
        · rfl
        next hx => rw [ite_eq_right hx] at nonzero; exact (nonzero rfl).elim
      rw [← copied]
      change number v = number v - 1 + 1
      omega
    have live := bal.holds p d j pointsTo
    let a := openFileAddr lm j.val
    let t := memStore m (fdAddr lm c d) v
    have old : (openFile t j).refs ≠ 0 := by
      rw [Linked.openFile_eq]
      change (memLoad (memStore m _ v) (Linked.fileField j.val 0) 32).toNat ≠ 0
      rw [linked_ref, store_entry_refs, reference_count]
      exact fun eq => live (UInt32.toNat_inj.mp eq)
    have res := Linked.refs_store t j (memLoad t a 32 + 1) (fun _ => old)
    rw [linked_ref] at res
    exact res

theorem fork_tables (diff : p ≠ c) (bound : Bounded m p)
    (empty : ∀ f, (ramReadU16 m (fdAddr lm c f)).toNat = 0)
    (bal : Balanced m) (n : Nat) (hn : n ≤ 32) :
    PreservesTables m (forkPrefix m p c n) := by
  induction n with
  | zero => exact Linked.PreservesTables.refl _
  | succ n ih =>
    have lt : n < 32 := by omega
    have src := (fork_inputs diff bound empty ⟨n,lt⟩).2
    have prev := fork_balanced diff bound empty bal n (by omega)
    rw [forkPrefix, dite_eq_left lt]
    exact Linked.PreservesTables.trans (ih (by omega)) (forkStep_tables prev c src)

end Kernel.Proofs.Direct.FsRecovery
