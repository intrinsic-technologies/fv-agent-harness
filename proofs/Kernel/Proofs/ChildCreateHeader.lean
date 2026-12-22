import Kernel.Proofs.ChildCreateReplySpec
import Kernel.Proofs.FsSyscallPipe2Final
import Kernel.Proofs.PrepMapRead
import Kernel.Proofs.ChildCreateSpec
import Kernel.Proofs.FsSyscallPipe2Made
import Kernel.Proofs.FsRecoverySysCloseRetains

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000
namespace Kernel.Proofs.Direct.ChildCreate
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open Kernel.Proofs.KernelObjects.FdPipe (pipeHeader)
open Kernel.Proofs.KernelObjects.FdPipe.Linked (pipeField)
open SlotModel.FsRun.Pipe2
variable {m n : Ram} {q : Fin 16} {j k : Fin 128}

private theorem pipeField_read (m : Ram) (q : Fin 16) {off : Nat} (small : off ≤ 16) :
    field m q off = (memLoad m (pipeField q.val off) 32).toNat := by
  rw [FsRun.linked_pipe, PrepMap.load32]
  · rfl
  · have bound := FsRun.pipe_nat q.isLt
    rw [addr_sum (Transport.pipeAddr FsRun.lm q.val) off (by omega)]
    omega

theorem field_used (m : Ram) (q : Fin 16) :
    field m q 0 = (pipeHeader m q).used :=
  pipeField_read m q (by decide)

theorem field_head (m : Ram) (q : Fin 16) :
    field m q 12 = (pipeHeader m q).head :=
  pipeField_read m q (by decide)

theorem field_count (m : Ram) (q : Fin 16) :
    field m q 16 = (pipeHeader m q).count :=
  pipeField_read m q (by decide)

theorem field_frame (fr : Frame FsRun.TableBytes m n) (q : Fin 16) :
    field n q 0 = field m q 0 ∧ field n q 12 = field m q 12 ∧
      field n q 16 = field m q 16 := by
  simp only [field_used,field_head,field_count,FsRun.TableBytes.header fr,
    and_self]

theorem header_reset
    (eq : pipeHeader n q = pipeHeader (allocRam m q.val j.val k.val) q) :
    field n q 0 = 1 ∧ field n q 12 = 0 ∧ field n q 16 = 0 := by
  have endEq : pipeHeader (allocRam m q.val j.val k.val) q = pipeHeader (hdrRam m q.val) q := by
    unfold allocRam
    rw [stack_header _ _ _ (by decide) (by decide),row_pipe k.isLt true]
    unfold midRam
    rw [stack_header _ _ _ (by decide) (by decide),row_pipe j.isLt false]
  rw [field_used,field_head,field_count,eq,endEq]
  obtain ⟨u,_,_,h,c⟩ := FsRun.header_written m q.isLt
  have a0 : pipeField q.val 0 = Transport.pipeAddr FsRun.lm q.val := by
    rw [FsRun.linked_pipe]
    exact BitVec.add_zero _
  have a12 : pipeField q.val 12 = Transport.pipeAddr FsRun.lm q.val + 12 :=
    FsRun.linked_pipe _ 12
  have a16 : pipeField q.val 16 = Transport.pipeAddr FsRun.lm q.val + 16 :=
    FsRun.linked_pipe _ 16
  refine ⟨?_,?_,?_⟩
  · show (memLoad (hdrRam m q.val) (pipeField q.val 0) 32).toNat = 1
    rw [a0]
    exact congrArg BitVec.toNat u
  · show (memLoad (hdrRam m q.val) (pipeField q.val 12) 32).toNat = 0
    rw [a12]
    exact congrArg BitVec.toNat h
  · show (memLoad (hdrRam m q.val) (pipeField q.val 16) 32).toNat = 0
    rw [a16]
    exact congrArg BitVec.toNat c

end Kernel.Proofs.Direct.ChildCreate

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000
namespace Kernel.Proofs.Direct.ChildCreate
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open Kernel.Proofs.KernelObjects.FdPipe (openFile pipeHeader slotNumber)
open SlotModel.FsRun.Pipe2 (Installed InstalledEnds cell_nat cell_eq)
open SlotModel.FsRecovery.Close (file_fields)
open FsRun (RuntimeTables Balanced number)
open ProcessView (link)

variable {m : Ram} {y : PlatformState} {q : Fin 16} {j k : Fin 128}

private theorem newCell {f : Fin 32} {wr : Bool} (bal : Balanced y.cpu.external)
    (num : number y.cpu.external 1 f = j.val + 1)
    (kind : (openFile y.cpu.external j).kind = (if wr then 4 else 3))
    (obj : (openFile y.cpu.external j).obj = q.val) : Binding y 1 f.val q wr := by
  obtain ⟨tag,row⟩ := file_fields y.cpu.external j (idx := j.val+1) rfl
  exact ⟨f,j,rfl,⟨num,bal.holds 1 f j num⟩,tag.symm.trans kind,row.symm.trans obj⟩

theorem endpoints {w : World.InitialWorld} (rt : RuntimeTables w m)
    (post : Balanced y.cpu.external) (cells : Installed m y.cpu.external 1 2 3 j k)
    (ends : InstalledEnds m y.cpu.external q j k) (fresh : (pipeHeader m q).used = 0)
    (zj : (openFile m j).refs = 0) (zk : (openFile m k).refs = 0) :
    Binding y 1 2 q false ∧ Binding y 1 3 q true ∧
    ∀ p fd wr, Binding y p fd q wr → p = 1 ∧ fd = (if wr then 3 else 2) := by
  have rd : number y.cpu.external 1 2 = j.val+1 :=
    cell_nat _ 1 2 (v := j.val+1) (by omega) cells.cell0
  have wrt : number y.cpu.external 1 3 = k.val+1 :=
    cell_nat _ 1 3 (v := k.val+1) (by omega) cells.cell1
  refine ⟨newCell (f := 2) (wr := false) post rd ends.row1.2.1 ends.row1.2.2,
    newCell (f := 3) (wr := true) post wrt ends.row2.2.1 ends.row2.2.2,?_⟩
  rintro p fd wr ⟨f,o,rfl,⟨num,_⟩,kind,obj⟩
  change number y.cpu.external p f = o.val+1 at num
  obtain ⟨tag,row⟩ := file_fields y.cpu.external o (idx := o.val+1) rfl
  have kt : (openFile y.cpu.external o).kind = (if wr then 4 else 3) := tag.trans kind
  have ot : (openFile y.cpu.external o).obj = q.val := row.trans obj
  by_cases hit : p = 1 ∧ (f = 2 ∨ f = 3)
  · rcases hit with ⟨rfl,rfl | rfl⟩
    · have eq : o = j := Fin.ext (Nat.add_right_cancel (num.symm.trans rd))
      rw [eq,ends.row1.2.1] at kt
      cases wr
      · exact ⟨rfl,rfl⟩
      · exact False.elim (by revert kt; decide)
    · have eq : o = k := Fin.ext (Nat.add_right_cancel (num.symm.trans wrt))
      rw [eq,ends.row2.2.1] at kt
      cases wr
      · exact False.elim (by revert kt; decide)
      · exact ⟨rfl,rfl⟩
  · have prior : slotNumber m p f = o.val + 1 := by
      rw [FsRun.slot_read,cell_eq (cells.cells p f hit)]
      exact num
    have live := FsRun.active_refs rt.balanced prior
    have nj : o ≠ j := by intro eq; subst o; exact live zj
    have nk : o ≠ k := by intro eq; subst o; exact live zk
    rw [ends.rows o nj nk] at kt ot
    have dir : (openFile m o).kind = 3 ∨ (openFile m o).kind = 4 := by
      cases wr
      · exact .inl kt
      · exact .inr kt
    have used := rt.ends.holds live dir ot
    exact False.elim (Nat.zero_ne_one (fresh.symm.trans used))

end Kernel.Proofs.Direct.ChildCreate
