import Kernel.Proofs.FsRunEnds
import Kernel.Proofs.FsRecoveryForkTables

namespace Kernel.Proofs.Direct.FsRun
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Transport
open Kernel.Proofs.KernelObjects.FdPipe
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {m : Ram} {i : Fin 16} {fd : Fin 32} {j : Fin 128} {p : Fin 16}

theorem active_refs (bal : Balanced m)
    (slot : slotNumber m i fd = j.val+1) : (openFile m j).refs ≠ 0 := by
  rw [slot_read] at slot
  have ne := bal.holds i fd j slot
  rw [FsRecovery.file_refs]
  intro zero
  exact ne (UInt32.toBitVec_inj.mp (BitVec.eq_of_toNat_eq zero))

theorem active_object (tables : FdTables m) (bal : Balanced m)
    (slot : slotNumber m i fd = j.val+1) :
    ValidObject (openFile m j).kind (openFile m j).obj :=
  tables.objects j (active_refs bal slot)

theorem active_pipe (tables : FdTables m) (bal : Balanced m) (ends : Ends m)
    (slot : slotNumber m i fd = j.val+1)
    (tag : (openFile m j).kind = 3 ∨ (openFile m j).kind = 4) :
    ∃ p : Fin 16, (openFile m j).obj = p.val ∧ (pipeHeader m p).used = 1 ∧
      (pipeHeader m p).head < 4096 ∧ (pipeHeader m p).count ≤ 4096 := by
  have bound : (openFile m j).obj < 16 := by
    rcases active_object tables bal slot with ⟨kinds,_⟩ | ⟨_,lt⟩
    · omega
    · exact lt
  let p : Fin 16 := ⟨_,bound⟩
  have one := ends.holds (p := p) (active_refs bal slot) tag rfl
  have hdr := tables.pipes p (by omega)
  exact ⟨p,rfl,one,hdr.1,hdr.2.1⟩

theorem active_pipe_load (tables : FdTables m) (bal : Balanced m) (ends : Ends m)
    (slot : (memLoad m (fdAddr lm i fd) 16).toNat = j.val+1)
    (tag : memLoad m (openFileAddr lm j.val+4) 32 = 3 ∨
      memLoad m (openFileAddr lm j.val+4) 32 = 4) :
    ∃ p : Fin 16, (memLoad m (openFileAddr lm j.val+8) 32).toNat = p.val ∧
      (memLoad m (pipeAddr lm p.val) 32).toNat = 1 ∧
      (memLoad m (pipeAddr lm p.val+12) 32).toNat < 4096 ∧
      (memLoad m (pipeAddr lm p.val+16) 32).toNat ≤ 4096 := by
  have entry : slotNumber m i fd = j.val+1 := by
    rw [Linked.slotNumber_eq,linked_slot]
    exact slot
  have endpoint : (openFile m j).kind = 3 ∨ (openFile m j).kind = 4 := by
    rw [file_read]
    rcases tag with rd | wr
    · exact .inl (congrArg BitVec.toNat rd)
    · exact .inr (congrArg BitVec.toNat wr)
  obtain ⟨q,obj,used,head,count⟩ := active_pipe tables bal ends entry endpoint
  rw [file_read] at obj
  rw [Linked.pipeHeader_eq,linked_pipe,linked_pipe,linked_pipe,linked_pipe,linked_pipe,
    BitVec.add_zero] at used head count
  exact ⟨q,obj,used,head,count⟩

end Kernel.Proofs.Direct.FsRun
