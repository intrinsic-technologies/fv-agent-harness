import Kernel.Proofs.RegistryUnused
import Kernel.Proofs.FsRunEmpty
import Kernel.Proofs.FsRunRefs

namespace Kernel.Proofs.Registry
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open Direct KernelObjects.FdPipe
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {m : Ram} {k : Nat}

theorem descriptor_number (h : RoleLoader.Descriptors m 8) (i : Fin 16) (d : Fin 32) :
    (ramReadU16 m (Transport.fdAddr FsRun.lm i d)).toNat = Transport.endpoint i.val d.val := by
  change (ramReadU16 m (RoleLoader.fd i d)).toNat = _
  rw [FsRun.fd_low,h.final]
  unfold Transport.endpoint
  split <;> decide

theorem boot_object (h : FsRun.BootPipes k m) (j : Fin 128) (used : j.val < 2*k) :
    ((openFile m j).kind = 3 ∨ (openFile m j).kind = 4) ∧ (openFile m j).obj < 16 := by
  obtain ⟨_,tag,obj,_,_⟩ := h.files j.val used
  rw [FsRun.file_read]
  dsimp only
  rw [tag,obj,BitVec.toNat_ofNat,BitVec.toNat_ofNat]
  have := h.bound
  omega

theorem boot_header (h : FsRun.BootPipes k m) (i : Fin 16)
    (used : (pipeHeader m i).used ≠ 0) :
    (pipeHeader m i).head = 0 ∧ (pipeHeader m i).count = 0 ∧
    (pipeHeader m i).readers = 1 ∧ (pipeHeader m i).writers = 1 := by
  have lt : i.val < k := by
    apply Nat.lt_of_not_ge
    intro ge
    apply used
    rw [Linked.pipeHeader_eq,linked_pipe i 0,BitVec.add_zero,h.unused i.val (by omega) i.isLt]
    rfl
  obtain ⟨_,readers,writers,head,count⟩ := h.pipes _ lt
  rw [Linked.pipeHeader_eq,linked_pipe i 4,linked_pipe i 8,linked_pipe i 12,linked_pipe i 16]
  exact ⟨congrArg BitVec.toNat head,congrArg BitVec.toNat count,
    congrArg BitVec.toNat readers,congrArg BitVec.toNat writers⟩

theorem boot_fd_tables (h : RoleLoader.PipeTables 4 m) (empty : UnusedRows 4 m)
    (pres : Present m) : FdTables m := by
  refine ⟨fd_present pres,?_,?_,?_,?_⟩
  · intro i d
    rw [FsRun.slot_read,descriptor_number h.descriptors]
    exact Nat.le_trans (RoleLoader.endpoint_bound _ _) (by decide)
  · intro j refs
    right
    apply boot_object h.files j
    apply Nat.lt_of_not_ge
    intro ge
    apply refs
    rw [FsRun.file_read]
    exact congrArg BitVec.toNat (h.files.free j.val (by omega) j.isLt)
  · intro i busy
    obtain ⟨head,count,rd,wr⟩ := boot_header h.files i busy
    rw [head,count,rd,wr]
    decide
  · intro _ _ j kind
    by_cases active : j.val < 2*4
    · have := (boot_object h.files j active).1
      omega
    · rw [FsRun.file_read] at kind
      dsimp only at kind
      rw [empty.kind j (by omega)] at kind
      exact absurd kind (by decide)

theorem boot_refs (h : FsRun.BootPipes 4 m) (j : Fin 128) :
    (ramReadU32 m (Transport.openFileAddr FsRun.lm j.val)).toNat =
      if j.val < 8 then 1 else 0 := by
  by_cases lt : j.val < 8
  · rw [ite_eq_left lt,(h.final.2 ⟨j.val,lt⟩).1]
    rfl
  · rw [ite_eq_right lt]
    let a := Transport.openFileAddr FsRun.lm j.val
    let u : Uart.Bus := ⟨m,0,[],[]⟩
    have bound : a.toNat + 4 ≤ 2^30 := by
      unfold a
      rw [FsRun.file_nat j.isLt]
      omega
    have zero : ramReadU32 m a = 0 := UInt32.toBitVec_inj.mp
      ((BusMemory.load_dword u a bound).symm.trans ((BusMemory.load_ram u a 32 bound).trans
        (h.free j.val (by omega) j.isLt)))
    change (ramReadU32 m a).toNat = 0
    rw [zero]
    rfl

theorem boot_aliases (h : RoleLoader.Descriptors m 8) (j : Fin 128) :
    FsRun.aliases m j = if j.val < 8 then 1 else 0 := by
  simp only [FsRun.aliases,FsRun.points,descriptor_number h]
  by_cases lt : j.val < 8
  · rw [ite_eq_left lt]
    have cases : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 ∨ j.val = 3 ∨
        j.val = 4 ∨ j.val = 5 ∨ j.val = 6 ∨ j.val = 7 := by omega
    rcases cases with eq|eq|eq|eq|eq|eq|eq|eq <;> rw [eq] <;> rfl
  · rw [ite_eq_right lt]
    have none (i d : Nat) : Transport.endpoint i d ≠ j.val + 1 := by
      have := RoleLoader.endpoint_bound i d
      omega
    simp only [none, ↓reduceIte]
    rfl

theorem boot_balanced (h : RoleLoader.PipeTables 4 m) : FsRun.Balanced m :=
  fun j => (boot_refs h.files j).trans (boot_aliases h.descriptors j).symm

theorem BootFiles.finish (h : BootFiles 4 m) (pres : Present m) :
    FdTables m ∧ FsRun.Balanced m :=
  ⟨boot_fd_tables h.pipes h.unused pres,boot_balanced h.pipes⟩

end Kernel.Proofs.Registry
