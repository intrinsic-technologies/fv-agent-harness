import Kernel.Proofs.FsRecoveryFlags
import Kernel.Proofs.KernelTables.RuntimeFdTables
import Kernel.Proofs.FsRunChannels

namespace Kernel.Proofs.Direct.FsRun
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.World (InitialWorld)
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Transport Kernel.Proofs.Checked.Execution
open Kernel.Proofs.KernelObjects.FdPipe
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1100000

variable {m : Ram} {w : InitialWorld} {e : PlatformEnv}
  {sig : SignalSchedule} {b : PlatformState} {k : Nat}

theorem linked_slot (i : Fin 16) (d : Fin 32) :
    Linked.slotField i.val d.val = fdAddr lm i d := by
  rw [addr_eq,Linked.slotField_toNat (by omega),FsRecovery.descriptor_nat]

theorem linked_file (j off : Nat) :
    Linked.fileField j off = openFileAddr lm j + BitVec.ofNat 64 off := by
  change BitVec.ofNat 64 0x211d60 + BitVec.ofNat 64 (24*j+off) =
    BitVec.ofNat 64 (0x211d60+24*j) + BitVec.ofNat 64 off
  rw [← BitVec.ofNat_add,← BitVec.ofNat_add,Nat.add_assoc]

theorem linked_pipe (i off : Nat) :
    Linked.pipeField i off = pipeAddr lm i + BitVec.ofNat 64 off := by
  change BitVec.ofNat 64 0x212960 + BitVec.ofNat 64 (0x1018*i+off) =
    BitVec.ofNat 64 (0x212960+0x1018*i) + BitVec.ofNat 64 off
  rw [← BitVec.ofNat_add,← BitVec.ofNat_add,Nat.add_assoc]

theorem slot_read (m : Ram) (i : Fin 16) (d : Fin 32) :
    slotNumber m i d = (ramReadU16 m (fdAddr lm i d)).toNat := by
  rw [Linked.slotNumber_eq,linked_slot,(FsRecovery.descriptor_reads m i d).1]
  rfl

theorem file_read (m : Ram) (j : Fin 128) :
    let a := openFileAddr lm j.val
    openFile m j = ⟨(memLoad m a 32).toNat,(memLoad m (a+4) 32).toNat,
      (memLoad m (a+8) 32).toNat⟩ := by
  rw [Linked.openFile_eq,linked_file,linked_file,linked_file,BitVec.add_zero]
  rfl

end Kernel.Proofs.Direct.FsRun
