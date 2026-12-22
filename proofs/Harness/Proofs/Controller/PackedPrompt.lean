import Harness.Proofs.Controller.Owner
import Harness.Proofs.Controller.PackedEntry

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
namespace JobChannel.Controller.Built

open JobChannel.Startup Kernel.Spec.World

def matchesAt (f : Nat → UInt8) (offset : Nat) : Bytes → Bool
  | [] => true
  | x::xs => (f offset == x) && matchesAt f (offset+1) xs

theorem matchByte {f : Nat → UInt8} {offset : Nat} {b : Bytes}
    (h : matchesAt f offset b = true) (i : Nat) (lt : i < b.length) :
    f (offset+i) = b[i] := by
  induction b generalizing i offset with
  | nil => contradiction
  | cons a b ih =>
    rw [matchesAt,Bool.and_eq_true,beq_iff_eq] at h
    cases i with
    | zero => exact h.1
    | succ i =>
      rw [List.getElem_cons_succ,show offset + (i+1) = offset+1+i by omega]
      exact ih h.2 _ (by simpa using lt)

theorem chunkAt {ed : Edition} {offset : Nat} {b : Bytes}
    (h : matchesAt (atOffset ed) (0x2000+offset) b = true) :
    Chunk (image ed) offset b := by
  intro i
  rw [byte,← Nat.add_assoc]
  exact matchByte h i.val i.isLt

theorem first (ed : Edition) : Chunk (image ed) 0 (owner ed).start := by
  intro i
  have le : ed.length = initialSize ed := by cases ed <;> rfl
  have hi : i.val < initialSize ed := Nat.lt_of_lt_of_eq i.isLt ((lengths ed).1.trans le)
  have small : initialSize ed ≤ 1283 := by cases ed <;> exact of_decide_eq_true rfl
  rw [byte,atOffset,ite_eq_left (by unfold count; omega),ite_eq_left (by omega)]
  simp only [Nat.zero_add,Nat.add_sub_cancel_left,List.getElem?_eq_getElem i.isLt,Option.getD_some]

theorem last (ed : Edition) : Chunk (image ed) ed.afterStart (owner ed).last := by
  apply chunkAt
  cases ed <;> exact of_decide_eq_true (by kernel_rfl)

theorem file (ed : Edition) : File (image ed) ed (owner ed) :=
  ⟨startup ed,text ed,(layoutOf (byte ed)).1,(lengths ed).1,(lengths ed).2,first ed,last ed⟩

end JobChannel.Controller.Built
