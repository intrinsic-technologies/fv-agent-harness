import Kernel.Proofs.ProcessPipeCall
import Kernel.Proofs.DwordCompareWritePhysical

namespace Kernel.Proofs.Direct.ProcessPipeCall
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.PageTable Kernel.Spec.World Kernel.Spec.Statement
open Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.ProcessView hiding Frame
open Kernel.Proofs.Direct.PrepCopy hiding Copied
open Kernel.Proofs.Direct.SlotModel.DwordCompare
open Kernel.Proofs.Direct.SlotModel.FsRecovery.Close (read_dword)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 450000

variable {s : TraceStates} {j k d t n : Nat} {p : Rings.Pipe}
  {i : Fin 16} {w : InitialWorld} {x y : View} {sp ret : Addr} {m r : Ram}

theorem baseEq (p : Rings.Pipe) :
    Rings.base p = Pipe.base (row p) := by
  change BitVec.ofNat 64 (0x212960 + p.val * 0x1018) =
    BitVec.ofNat 64 (0x212960 + 0x1018 * p.val)
  rw [Nat.mul_comm]

theorem countEq (s : TraceStates) (t : Nat) (p : Rings.Pipe) :
    Rings.count s t p =
      (Pipe.count (s t).cpu.external (row p)).toNat := by
  rw [Rings.count,baseEq]
  exact (read_dword _ (Pipe.countAddr (row p)) (by rw [Pipe.count_nat]; omega)).symm

theorem headEq (s : TraceStates) (t : Nat) (p : Rings.Pipe) :
    (ramReadU32 (s t).cpu.external (Rings.base p + 12)).toNat =
      (Pipe.head (s t).cpu.external (row p)).toNat := by
  rw [baseEq]
  exact (read_dword _ (Pipe.headAddr (row p)) (by rw [Pipe.head_nat]; omega)).symm

theorem cellEq (s : TraceStates) (t : Nat) (p : Rings.Pipe)
    (start : BitVec 32) (j : Nat) :
    Rings.cell s t p ((start.toNat+j)%4096) =
      ramReadByte (s t).cpu.external (Pipe.ring (row p) start j) := by
  rw [Rings.cell,baseEq,BitVec.ofNat_add,← BitVec.add_assoc]
  rfl

theorem countKeep (fr : Frame FsRun.Records m r) (q : Fin 16) :
    Pipe.count r q = Pipe.count m q := by
  have := Pipe.count_nat q
  refine fr.load (a := Pipe.countAddr q) (n := 32) ⟨by omega,by omega,?_⟩
  intro a lo hi
  unfold FsRun.Records
  omega

theorem addressKeep {a : Addr} {va : Nat} {wr : Bool}
    (tree : UserState.Tree m i) (fr : Frame (c6iMetalLayout.slotTables i).contains m r) :
    userByteAddress m i va wr a ↔ userByteAddress r i va wr a := by
  have walk : walkUserVa r (c6iMetalLayout.slotPml4 i) va =
      walkUserVa m (c6iMetalLayout.slotPml4 i) va := tree.holds.walk_frame fr _ _ _ _
  unfold userByteAddress
  rw [walk]

theorem tailCell (s : TraceStates) (t : Nat) (p : Rings.Pipe)
    (head count : BitVec 32) (j : Nat) :
    Rings.cell s t p ((head.toNat + (count.toNat+j)) % Rings.capacity) =
      ramReadByte (s t).cpu.external (Pipe.ring (row p) (head+count) j) := by
  rw [← cellEq]
  congr 1
  rw [BitVec.toNat_add]
  unfold Rings.capacity
  omega

def pushed (s : TraceStates) (k d : Nat) (p : Rings.Pipe) (n : Nat) : List UInt8 :=
  List.ofFn fun a : Fin n => Rings.cell s (k+(d+1)) p
    ((Rings.front s k p d + (Rings.count s (k+d) p + a.val)) % Rings.capacity)

theorem pushCommit (live : Rings.live s k p (d+1)) (pos : 0 < n)
    (progress : Rings.count s (k+(d+1)) p = Rings.count s (k+d) p + n) :
    Commit s k (k+d) p true (pushed s k d p n) := by
  refine ⟨by omega,?_⟩
  rw [Nat.add_sub_cancel_left]
  refine ⟨live,?_,?_⟩
  · intro empty
    have len := congrArg List.length empty
    simp only [pushed,List.length_ofFn,List.length_nil] at len
    omega
  · simp only [ite_true]
    rw [progress,Nat.add_sub_cancel_left]
    rfl

theorem writeBytes (h : SlotModel.DwordCompare.Write.RingBytes x i (row p)
      (s (k+(d+1))).cpu.external)
    (head : Rings.front s k p d = (Pipe.head x.ram (row p)).toNat)
    (count : Rings.count s (k+d) p = (Pipe.count x.ram (row p)).toNat)
    (len : x.regs[1] = (s j).cpu.GPR[2]) (va : x.regs[2] = (s j).cpu.GPR[6])
    (tree : UserState.Tree (s j).cpu.external i)
    (back : UserRun.SlotBacked (s j).cpu.external i)
    (tables : Frame (c6iMetalLayout.slotTables i).contains (s j).cpu.external x.ram)
    (slot : Frame (c6iMetalLayout.slotRange i).contains (s j).cpu.external x.ram) :
    Copied s i j (k+d) p true
      (pushed s k d p (SlotModel.DwordCompare.Write.count x.regs[1])) := by
  simp only [Copied,ite_true]
  refine ⟨?_,?_⟩
  · rw [pushed,List.length_ofFn,len]
    rfl
  intro a ha
  simp only [pushed,List.length_ofFn] at ha
  obtain ⟨q,map,data⟩ := h a ha
  rw [va] at map
  have old := (addressKeep tree tables).mpr map
  have inSlot := userByteAddress_in_slot old
  have present := back q inSlot
  refine ⟨true,q,old,?_⟩
  simp only [pushed,List.getElem_ofFn]
  simp only [head,count,tailCell]
  unfold ramReadByte
  change peek (s j).cpu.external q = some ((peek (s (k+(d+1))).cpu.external
    (Pipe.ring (row p) (Pipe.head x.ram (row p) + Pipe.count x.ram (row p)) a)).getD 0)
  rw [data,slot q inSlot]
  cases eq : peek (s j).cpu.external q with
  | none => rw [eq] at present; contradiction
  | some b => rfl

end Kernel.Proofs.Direct.ProcessPipeCall
