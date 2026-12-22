import Kernel.Proofs.RegistryEmpty
import Kernel.Proofs.FsRunBootPipes
import Kernel.Proofs.KernelTables.RuntimeFdTables
import Kernel.Proofs.KernelObjects.Ramfs.Invariants

namespace Kernel.Proofs.Registry

open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Proofs.Checked.Execution
open Kernel.Spec.World (InitialWorld)
open Kernel.Spec.Guarantees
open Direct KernelObjects.FdPipe
set_option autoImplicit false

local notation "lm" => KernelLinkMap.pinned

variable {m : Ram} {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {k : Nat}

theorem linked_slot (i : Fin 16) (d : Fin 32) :
    Linked.slotField i.val d.val = Transport.fdAddr lm i d := by
  unfold Linked.slotField Transport.fdAddr Transport.proc
  rw [← BitVec.ofNat_add,← BitVec.ofNat_add]
  change BitVec.ofNat 64 (0x20d210 + (912 * i.val + 776 + 4 * d.val)) =
    BitVec.ofNat 64 (0x20d210 + 912 * i.val + (776 + 4 * d.val))
  rw [Nat.add_assoc, Nat.add_assoc]

theorem linked_file (i : Fin 128) (off : Nat) :
    Linked.fileField i.val off = Transport.openFileAddr lm i.val + BitVec.ofNat 64 off := by
  unfold Linked.fileField Transport.openFileAddr
  rw [← BitVec.ofNat_add,← BitVec.ofNat_add, Nat.add_assoc]
  rfl

theorem linked_pipe (i : Fin 16) (off : Nat) :
    Linked.pipeField i.val off = Transport.pipeAddr lm i.val + BitVec.ofNat 64 off := by
  unfold Linked.pipeField Transport.pipeAddr
  rw [← BitVec.ofNat_add,← BitVec.ofNat_add, Nat.add_assoc]
  rfl

theorem file_kind (m : Ram) (j : Fin 128) :
    (openFile m j).kind = (KernelObjects.Ramfs.ofKind m j.val).toNat := by
  rw [Linked.openFile_eq,linked_file j 4]
  rfl

theorem file_obj (m : Ram) (j : Fin 128) :
    (openFile m j).obj = (KernelObjects.Ramfs.ofObj m j.val).toNat := by
  rw [Linked.openFile_eq,linked_file j 8]
  rfl

theorem no_key_fd (h : FdTables m) (j : Nat) (hj : j < 128) :
    ¬ (KernelObjects.Ramfs.ofKind m j = 1 ∧ KernelObjects.Ramfs.ofObj m j = 2) := by
  rintro ⟨kind,obj⟩
  let i : Fin 128 := ⟨j,hj⟩
  apply h.fileExclusion 2 (.inl rfl) i
  · rw [file_kind]
    exact congrArg BitVec.toNat kind
  · rw [file_obj]
    exact congrArg BitVec.toNat obj

theorem EmptyFiles.fd_tables (h : EmptyFiles m) (pres : Present m) : FdTables m := by
  refine ⟨fd_present pres,?_,?_,?_,?_⟩
  · intro i d
    rw [Linked.slotNumber_eq,linked_slot,h.handle]
    decide
  · intro j pos
    apply False.elim
    apply pos
    rw [Linked.openFile_eq,linked_file j 0,BitVec.add_zero,(h.refs_value j).ram rfl]
    rfl
  · intro j pos
    apply False.elim
    apply pos
    rw [Linked.pipeHeader_eq,linked_pipe j 0,BitVec.add_zero,(h.pipe_value j).ram rfl]
    rfl
  · intro _ _ j one
    rw [file_kind] at one
    have zero : KernelObjects.Ramfs.ofKind m j.val = 0 := h.kind j
    rw [zero] at one
    exact absurd one (by decide)

theorem EmptyFiles.boot_pipes (h : EmptyFiles m) : FsRun.BootPipes 0 m :=
  FsRun.BootPipes.empty (fun j => (h.refs_value j).ram rfl)
    (fun j => (h.pipe_value j).ram rfl)

end Kernel.Proofs.Registry
