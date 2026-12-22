import Kernel.Proofs.ProcessFilesReadByte
import Kernel.Proofs.HighCertBulkPlan

namespace Kernel.Proofs.Direct.ProcessFiles
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Guarantees Kernel.Spec.PageTable
open SlotModel.SysRead
open Direct.PrepCopy.Pipe (buf)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

variable {m n : Ram} {i : Fin 16} {o : Fin 128} {x y z : View} {s ret : Addr}

def Delivered (x : View) (o : Fin 128) (i : Fin 16) (m : Ram) : Prop :=
  ∀ j, j < actual x o → ∃ p, userByteAddress x.ram i (x.regs[2].toNat + j) true p ∧
    peek m p = some (SlotModel.FsRun.Read.fileByte x.ram (inode x.ram o)
      ((offset x.ram o).toNat+j))

theorem Delivered.frame (done : Delivered x o i m)
    (fr : Frame (c6iMetalLayout.slotRange i).contains m n) : Delivered x o i n := by
  intro j hj
  obtain ⟨p,addr,val⟩ := done j hj
  exact ⟨p,addr,(fr p (userByteAddress_in_slot addr)).trans val⟩

theorem copyDelivered (st : Stack s) (tree : UserState.Tree x.ram i)
    (b : FileBuffer i s ret o x y) (data : BufferData x o y.ram)
    (cp : Copied true i s x.regs[2] (bump (actual x o)) y z)
    (ok : copyValue x.ram i x.regs[2] (bump (actual x o)) = 0) : Delivered x o i z.ram := by
  obtain ⟨u,v,send,r,tested⟩ := cp
  have pages : Frame (SlotInit.pages i) x.ram u.ram :=
    (b.src.stored st send).mono fun _ hp => st.tables hp
  have ax : v.regs[0] = 0 :=
    r.result.trans ((Direct.UserCopy.Access.result_frame pages _ _ _).trans ok)
  intro j hj
  have small := actual_le x o
  obtain ⟨p,addr,eq⟩ := r.bytes ax j (by rw [bump,addr_nat (by omega)]; exact hj)
  refine ⟨p,(SlotModel.HighCert.address_pages tree pages).mp addr,?_⟩
  have start : peek u.ram (buf + bump j) = peek y.ram (buf + bump j) := by
    rw [send.mem]
    have high := st.lo
    have base : buf.toNat = 0x629980 := rfl
    apply st.push_frame
    unfold Window bump
    rw [addr_sum _ _ (by omega)]
    omega
  rw [tested.mem]
  exact (show peek v.ram p = peek u.ram (buf + bump j) from eq).trans (start.trans (data j hj))

end Kernel.Proofs.Direct.ProcessFiles
