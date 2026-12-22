import Kernel.Proofs.ChildDataSpec
import Kernel.Proofs.PrepCopyPipeTables

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000
namespace Kernel.Proofs.Direct.ChildData
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.PageTable
open Kernel.Spec.Guarantees.ProcessView (Slot BytesAt link)
open Kernel.Proofs.Direct.PrepCopy
open Kernel.Proofs.Direct.SlotModel.DwordCompare
open Kernel.Proofs.Direct.SlotModel.FsRecovery.Close (read_dword)
open Kernel.Proofs.Direct.ProcessPipeCall (countKeep headKeep loopHeader addressKeep)
open Kernel.Proofs.KernelObjects.FdPipe (pipeHeader openFile)

variable {w : InitialWorld} {s : TraceStates} {p i : Fin 16} {j t n : Nat}
  {x y : View} {sp ret ptr : Addr} {m r : Ram}

theorem countEq (s : TraceStates) (p : Fin 16) (t : Nat) :
    word s p t 16 = (Pipe.count (s t).cpu.external p).toNat :=
  (read_dword _ (Pipe.countAddr p) (by rw [Pipe.count_nat]; omega)).symm

theorem headEq (s : TraceStates) (p : Fin 16) (t : Nat) :
    word s p t 12 = (Pipe.head (s t).cpu.external p).toNat :=
  (read_dword _ (Pipe.headAddr p) (by rw [Pipe.head_nat]; omega)).symm

private theorem writerAtEntry (src : Write.Source w i sp ret x)
    (path : Write.PipePath i (sp+80) ret x p) :
    (pipeHeader x.ram p).writers ≠ 0 := by
  obtain ⟨d,o,_,slot,kind,obj⟩ := path.live
  have refs := FsRun.active_refs src.tables.balanced slot
  have tag : (openFile x.ram o).kind = 4 := by
    rw [FsRun.file_read]
    exact congrArg BitVec.toNat kind
  have target : (openFile x.ram o).obj = p.val := by
    rw [FsRun.file_read]
    exact obj
  rw [src.tables.ends.writers]
  exact Nat.ne_of_gt (FsRun.total_positive refs tag target)

private theorem writersBefore (src : Write.Source w i sp ret x)
    (path : Write.PipePath i (sp+80) ret x p) (stage : Write.Staged x i sp ret ptr true y)
    (written : Pipe.WriteBytes p y.ram n r) (pre : Frame FsRun.Records r (s t).cpu.external) :
    word s p t 8 ≠ 0 := by
  have kept : Pipe.FixedRows p x.ram (s t).cpu.external := by
    intro a h
    have bounds := h.1
    unfold Pipe.tableByte at bounds
    have untouched : Pipe.untouched (Pipe.ring p (Pipe.head y.ram p + Pipe.count y.ram p)) n a := by
      rintro k _ rfl
      apply h.2
      unfold Window
      rw [Pipe.head_nat,Pipe.ring_nat,Pipe.data_nat]
      omega
    exact (pre a ⟨by omega,by omega⟩).trans
      (((Pipe.Transfer.frame written) a untouched).trans
        ((stage.meta src.area) a (by unfold Write.belowBuffer; omega)))
  have before := writerAtEntry src path
  rw [← (Pipe.FixedRows.header kept p).2.2,Pipe.header_read] at before
  have addr : (Pipe.base p).toNat = 0x212960 + 0x1018*p.val := FsRun.pipe_nat p.isLt
  have add : (Pipe.base p + 8).toNat = (Pipe.base p).toNat + 8 := addr_sum _ 8 (by omega)
  exact fun zero => before ((read_dword _ (Pipe.base p + 8) (by omega)).trans zero)

private theorem headAfter (written : Pipe.WriteBytes p m n r)
    (post : Frame FsRun.Records (Pipe.writeRam p n m r) (s (t+1)).cpu.external) :
    word s p (t+1) 12 = (Pipe.head m p).toNat := by
  rw [headEq,headKeep post,← (loopHeader written).1]
  unfold Pipe.writeRam Pipe.head
  rw [read_past _ _ _ _ _ (by unfold Separate; rw [Pipe.count_nat,Pipe.head_nat]; omega)]

private theorem countAfter (post : Frame FsRun.Records (Pipe.writeRam p n m r)
    (s (t+1)).cpu.external) (room : (Pipe.count m p).toNat + n ≤ 4096) :
    word s p (t+1) 16 = (Pipe.count m p).toNat + n := by
  have stored : Pipe.count (Pipe.writeRam p n m r) p =
      Pipe.count m p + BitVec.ofNat 32 n := read_back _ _ _ (by decide) (by decide)
  rw [countEq,countKeep post,stored,BitVec.toNat_add,BitVec.toNat_ofNat]
  omega

private theorem cell (p : Fin 16) (hd cnt : BitVec 32) (d : Nat) :
    Transport.pipeAddr link p.val + BitVec.ofNat 64 (24 + (hd.toNat + cnt.toNat + d) % 4096) =
      Pipe.ring p (hd+cnt) d := by
  have eq : (hd.toNat + cnt.toNat + d) % 4096 = ((hd+cnt).toNat + d) % 4096 := by
    rw [BitVec.toNat_add]
    omega
  rw [eq,BitVec.ofNat_add,← BitVec.add_assoc]
  rfl

theorem payload_length (s : TraceStates) (p : Fin 16) (t : Nat) :
    (payload s p t).length = word s p (t+1) 16 - word s p t 16 := by
  simp only [payload,List.length_ofFn]

private theorem issuedBytes (src : Write.Input i sp ret x)
    (tree : UserState.Tree (s j).cpu.external i)
    (frame : Frame (UserState.Reads i) (s j).cpu.external x.ram)
    (stage : Write.Staged x i sp ret ptr true y)
    (written : Pipe.WriteBytes p y.ram (Write.count x.regs[1]) r)
    (post : Frame FsRun.Records (Pipe.writeRam p (Write.count x.regs[1]) y.ram r)
      (s (t+1)).cpu.external)
    (cnt : word s p t 16 = (Pipe.count y.ram p).toNat)
    (len : (payload s p t).length = Write.count x.regs[1]) :
    BytesAt (s j) i x.regs[2].toNat (payload s p t) := by
  have tables : Frame (c6iMetalLayout.slotTables i).contains (s j).cpu.external x.ram :=
    frame.mono fun _ hp => .inr (.inl (UserState.PageReads.slot hp))
  intro d hd
  have lt : d < Write.count x.regs[1] := by rw [← len]; exact hd
  obtain ⟨a,map,read⟩ := stage.bytes d lt
  have slot := userByteAddress_in_slot map
  have present := src.backing a slot
  refine ⟨true,a,(addressKeep tree tables).mpr map,?_⟩
  change peek y.ram (Pipe.scratch d) = peek x.ram a at read
  have region : FsRun.Records (Pipe.ring p (Pipe.head y.ram p + Pipe.count y.ram p) d) := by
    unfold FsRun.Records
    rw [Pipe.ring_nat,Pipe.data_nat]
    omega
  simp only [payload,List.getElem_ofFn]
  simp only [headAfter written post,cnt,cell]
  unfold ramReadByte
  change peek (s j).cpu.external a = some ((peek (s (t+1)).cpu.external
    (Pipe.ring p (Pipe.head y.ram p + Pipe.count y.ram p) d)).getD 0)
  rw [post _ region,written.copied d lt,read,← frame a (.inl slot)]
  cases ha : peek x.ram a with
  | none => rw [ha] at present; contradiction
  | some b => rfl

theorem storeData : StoreData := by
  intro w s p i j t x sp ret src path tree frame store
  obtain ⟨y,r,stage,room,written,pre,post⟩ := store
  have old : word s p t 16 = (Pipe.count y.ram p).toNat := by
    rw [countEq,countKeep pre,(loopHeader written).2]
  have new := countAfter post room
  have len : (payload s p t).length = Write.count x.regs[1] := by
    rw [payload_length,new,old,Nat.add_sub_cancel_left]
  refine ⟨?_,?_,writersBefore src path stage written pre,len,
    issuedBytes src.toInput tree frame stage written post old len⟩
  · rw [old,(stage.header src.area p).2]
  rw [new,(stage.header src.area p).2]

end Kernel.Proofs.Direct.ChildData
