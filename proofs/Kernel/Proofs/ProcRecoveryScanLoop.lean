import Kernel.Proofs.ProcRecoveryScanStep

namespace Kernel.Proofs.Direct.ProcRecovery.Scan
open X86.Machine X86Proofs Kernel.Proofs.KernelObjects.ElfLoader Kernel.Spec.Elf
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

def rowCost (kind : Nat) : Nat := if kind = 1 then 82 else 18

def spent (kind : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i+1 => spent kind i + rowCost (kind i)

def types (b : ByteArray) (i : Nat) := (parsePhdr b i).pType

structure Rows (src entry : Addr) (n : BitVec 16) (m : Ram) (kind : Nat → Nat) (j : Nat) : Prop where
  table : ValidatedPhdrs m n.toNat (elfSrcSize m src)
  kinds : ∀ i, i < n.toNat → (phType m (phAt i)).toNat = kind i
  index : j < n.toNat
  load : phType m (phAt j) = 1
  low : (phVa m (phAt j)).toNat ≤ entry.toNat
  high : entry.toNat < (Check.endVal m (phAt j)).toNat

structure Prefix (s src info entry : Addr) (n : BitVec 16) (m : Ram) (j i : Nat) (x : View) : Prop where
  position : if i = n.toNat then End s info false x else Head s src info n i x
  fixed : Fixed s src entry n x.ram
  acc : ∃ a, Values s a x.ram ∧ a.Bounds entry i ∧ (j < i → a.found = true)
  frame : Frame (outside s) m x.ram

variable {s ret src info entry : Addr} {n : BitVec 16} {m : Ram} {kind : Nat → Nat}
  {i j : Nat} {x y z : View}

theorem Rows.current (r : Rows src entry n m kind j) (h : Validate.Caller s ret src info z)
    (f : Frame (outside s) m x.ram) : Rows src entry n x.ram kind j := by
  have fr := scratch_frame h.low f
  have sz : elfSrcSize x.ram src = elfSrcSize m src := by
    refine size_frame (f.mono ?_) h.input.2.1 h.input.1
    intro p a
    have := h.afterSp
    have := h.separate
    unfold outside Window
    unfold Window at a
    omega
  have := r.index
  have := r.table.2.1
  obtain ⟨ty,_,va,_,ms⟩ := row_frame fr j (by omega)
  refine ⟨?_,?_,r.index,ty.trans r.load,?_,?_⟩
  · rw [sz]; exact table_frame fr r.table
  · intro i hi
    rw [(row_frame fr i (by omega)).1,r.kinds i hi]
  · rw [va]; exact r.low
  · rw [Check.endVal,ms,va]; exact r.high

theorem cycle (h : Validate.Caller s ret src info z) (r : Rows src entry n m kind j)
    (hi : i < n.toNat) (p : Prefix s src info entry n m j i x) :
    Cert (rowCost (kind i)) x (Prefix s src info entry n m j (i+1)) := by
  have here := r.current (x := x) h p.frame
  have c : Head s src info n i x := by
    have pos := p.position
    rw [ite_eq_right (Nat.ne_of_lt hi)] at pos
    exact pos
  obtain ⟨a,values,bounds,hit⟩ := p.acc
  have small := here.table.2.1
  have ty := here.kinds i hi
  obtain ⟨nd,ni,valid⟩ := here.table.2.2 i hi
  by_cases load : phType x.ram (phAt i) = 1
  · have one : kind i = 1 := ty.symm.trans (congrArg BitVec.toNat load)
    rw [rowCost,ite_eq_left one]
    have good := valid load
    refine (loadRow h c p.fixed values hi small load good).weaken fun _ q =>
      ⟨q.next,q.fixed,⟨_,q.values,bounds.update good,?_⟩,p.frame.trans q.frame⟩
    intro past
    simp only [Acc.update,cover,Bool.or_eq_true,decide_eq_true_eq]
    by_cases prev : j < i
    · exact .inl (hit prev)
    · have eq : i = j := by omega
      rw [eq]
      exact .inr ⟨here.low,here.high⟩
  · have ne : kind i ≠ 1 := fun e => load (BitVec.eq_of_toNat_eq (ty.trans e))
    rw [rowCost,ite_eq_right ne]
    refine (skipRow c hi small nd ni load).weaken ?_
    rintro y ⟨next,mem⟩
    have diff : j ≠ i := by intro e; rw [← e] at load; exact load here.load
    refine ⟨next,?_,⟨a,?_,bounds.skip,fun _ => hit (by omega)⟩,?_⟩
    · rw [mem]; exact p.fixed
    · rw [mem]; exact values
    · rw [mem]; exact p.frame

theorem iterate (h : Validate.Caller s ret src info z) (r : Rows src entry n m kind j)
    (p : Prefix s src info entry n m j 0 x) (i : Nat) (hi : i ≤ n.toNat) :
    Cert (spent kind i) x (Prefix s src info entry n m j i) := by
  induction i with
  | zero => exact .done p
  | succ k ih =>
    rw [spent]
    exact (ih (by omega)).bind fun _ q => cycle h r (by omega) q

end Kernel.Proofs.Direct.ProcRecovery.Scan
