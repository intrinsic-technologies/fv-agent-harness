import Kernel.Proofs.ProcessFileBytesScalarEnd
import Kernel.Proofs.ProcessFileBytesVectorStack

namespace Kernel.Proofs.Direct.ProcessFileBytes.Vector
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open ProcessView (Slot Call nr)
open ProcessView.Files (Inode Description Applied File generation size)
open SlotModel.DwordCompare.Write (Source filePos fileIndex)
open SlotModel.SysSeek (ReadByte)
open ProcessFiles.WriteLeaf (Blocks Result Splice)
open SlotModel.VectorIO (pick)
open SlotModel.VectorIO.Writev.File (Scalar)
open ProcessPipeVector (finishValue)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000

variable {s : TraceStates} {j k t a off n m : Nat} {acc v : Addr}

def bytes (v : Addr) : Nat := v.toInt.toNat

theorem bytes.ok (h : 0 ≤ v.toInt) : bytes v = v.toNat := by
  have := v.isLt
  unfold bytes
  rw [BitVec.toInt_eq_toNat_cond] at h ⊢
  split at h <;> rename_i sign
  · rw [ite_eq_left sign]
    omega
  omega

theorem bytes.add (bound : acc.toNat ≤ k * 4096) (room : k < 16)
    (small : Scalar v) (ok : v.msb = false) :
    (acc + v).toNat = acc.toNat + bytes v := by
  have le := Or.resolve_left small (by rw [ok]; decide)
  rw [BitVec.msb_eq_toInt,decide_eq_false_iff_not] at ok
  rw [bytes.ok (Int.not_lt.mp ok),BitVec.toNat_add,Nat.mod_eq_of_lt (by omega)]

theorem bytes.finish (bound : acc.toNat ≤ k * 4096) (room : k < 16) (small : Scalar v) :
    bytes (finishValue acc v) = acc.toNat + bytes v := by
  have low {r : Addr} (h : r.toNat ≤ 16*4096) : bytes r = r.toNat := by
    apply bytes.ok
    rw [BitVec.toInt_eq_toNat_cond,ite_eq_left (by omega)]
    omega
  unfold finishValue
  split
  · rename_i neg
    rw [BitVec.msb_eq_toInt,decide_eq_true_eq] at neg
    unfold pick
    split
    · rename_i zero
      rw [zero]
      simp
    have empty : bytes v = 0 := by unfold bytes; omega
    have cap := Nat.le_trans bound (Nat.mul_le_mul_right 4096 (Nat.le_of_lt room))
    rw [low cap,empty,Nat.add_zero]
  rename_i ok
  have sign : v.msb = false := by simpa using ok
  have sum := SlotModel.VectorIO.Writev.File.advance small sign bound room
  have cap := Nat.le_trans sum (Nat.mul_le_mul_right 4096 room)
  rw [low cap,bytes.add bound room small sign]

structure Transfer (s : TraceStates) (j k a off n : Nat) : Prop where
  order : j ≤ k
  extent : ∀ u : Inode,
    generation (s j).cpu.external u = generation (s k).cpu.external u ∧
    size (s k).cpu.external u = if u.val = a ∧ 0 < n then
      max (size (s j).cpu.external u) (off+n) else size (s j).cpu.external u
  stable : ∀ u p, p < size (s j).cpu.external u →
    ¬ (u.val = a ∧ off ≤ p ∧ p < off+n) → Stable s j k u p

theorem Transfer.trans (left : Transfer s j k a off n) (right : Transfer s k t a (off+n) m) :
    Transfer s j t a off (n+m) := by
  refine ⟨Nat.le_trans left.order right.order,?_,?_⟩
  · intro u
    obtain ⟨tag,len⟩ := left.extent u
    obtain ⟨tag',len'⟩ := right.extent u
    refine ⟨tag.trans tag',?_⟩
    rw [len',len]
    repeat' split
    all_goals omega
  intro u p old miss
  have first := left.stable u p old (fun h => miss ⟨h.1,h.2.1,by have := h.2.2; omega⟩)
  have live := (first k left.order (Nat.le_refl _)).2.1
  apply first.trans (right.stable u p live ?_) right.order
  rintro ⟨same,lo,hi⟩
  exact miss ⟨same,by omega,by omega⟩

variable [Kernel.Proofs.NetworkConfig]

theorem Transfer.scalar {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {i : Slot} {o : Description} {base ret : Addr} {b : PlatformState} {z : View} {C : Prop}
    (le : j ≤ k) (cover : CoveredPrefix e sig b j)
    (src : Source w i base ret (view (traceWith e sig b j)))
    (blocks : Blocks (traceWith e sig b j).cpu.external)
    (span : Span e sig (Marked w C (view (traceWith e sig b j)) o v e sig)
      j (traceWith e sig b j) k (traceWith e sig b k))
    (last : ∀ r : Unwritten (view (traceWith e sig b j)) o v,
      r.holds (traceWith e sig b k).cpu.external)
    (result : Result w (view (traceWith e sig b j)) i base ret o Splice z)
    (ax : z.regs[0] = v)
    (mt : Direct.HighCert.Matches (fun _ => False) z (view (traceWith e sig b k))) :
    Transfer (traceWith e sig b) j k (fileIndex (view (traceWith e sig b j)) o)
      (filePos (traceWith e sig b j).cpu.external o).toNat (bytes v) := by
  refine ⟨le,?_,?_⟩
  · intro u
    obtain ⟨tag,len⟩ := scalarExtent src blocks result ax mt u
    refine ⟨tag,?_⟩
    change size (traceWith e sig b k).cpu.external u = _
    rw [len]
    change (if u.val = fileIndex (view (traceWith e sig b j)) o ∧ 0 < v.toInt then
      max (size (traceWith e sig b j).cpu.external u)
        ((filePos (traceWith e sig b j).cpu.external o).toNat + v.toNat)
      else size (traceWith e sig b j).cpu.external u) = _
    by_cases pos : 0 < v.toInt
    · have h := bytes.ok (Int.le_of_lt pos)
      unfold bytes at h ⊢
      split <;> split <;> omega
    unfold bytes
    split <;> split <;> omega
  intro u p old miss
  have no : ¬ (u.val = fileIndex (view (traceWith e sig b j)) o ∧ 0 < v.toInt ∧
      (filePos (traceWith e sig b j).cpu.external o).toNat ≤ p ∧
      p < (filePos (traceWith e sig b j).cpu.external o).toNat + v.toNat) := by
    rintro ⟨target,pos,lo,hi⟩
    exact miss ⟨target,lo,by rw [bytes.ok (Int.le_of_lt pos)]; exact hi⟩
  let r : Unwritten (view (traceWith e sig b j)) o v := ⟨u,p,old,no⟩
  exact r.stable cover span (last r)

theorem Transfer.publish {i : Slot} {u : Inode} {o : Description} {l : Nat}
    (issue : Call pin s i l) (num : nr s l = 3)
    (held : File (s l) i (s l).cpu.GPR[7].toNat o u)
    (app : Applied s l t) (before : Backward s l j)
    (rows : Frame ReadByte (s l).cpu.external (s j).cpu.external)
    (run : Transfer s j t (fileIndex (view (s j)) o) (filePos (s j).cpu.external o).toNat
      (bytes (s t).cpu.GPR[0])) : Published s l t := by
  refine publication issue (by rw [num]; decide) held app before run.order rows ?_ ?_
  · intro inode
    obtain ⟨tag,len⟩ := run.extent inode
    refine ⟨tag,?_⟩
    rw [len]
    by_cases pos : 0 < (s t).cpu.GPR[0].toInt
    · have eq := bytes.ok (Int.le_of_lt pos)
      unfold bytes at eq ⊢
      split <;> split <;> omega
    unfold bytes
    split <;> split <;> omega
  intro inode p old miss
  apply run.stable inode p old
  rintro ⟨same,lo,hi⟩
  have pos : 0 < (s t).cpu.GPR[0].toInt := by unfold bytes at hi; omega
  rw [bytes.ok (Int.le_of_lt pos)] at hi
  exact miss ⟨same,pos,lo,hi⟩

end Kernel.Proofs.Direct.ProcessFileBytes.Vector
