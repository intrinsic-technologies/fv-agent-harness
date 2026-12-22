import Kernel.Proofs.ChildVectorAdvance
import Kernel.Proofs.ChildVectorCopy

namespace Kernel.Proofs.Direct.ChildVector
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.Direct.PrepCopy
open SlotModel.VectorIO
open SlotModel.DwordCompare
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 450000

structure Cursor (i p : Fin 16) (z a : PlatformState) (t : Addr) (k : Nat) (acc : Addr)
    (m : Ram) (pre rest : List Iovec) : Prop where
  table : Table z i (pre ++ rest)
  packed : Packed m (t+64) (pre ++ rest)
  index : pre.length = k
  full : Full pre
  total : acc.toNat = doneBytes pre
  count : (Pipe.count m p).toNat = (Pipe.count a.cpu.external p).toNat + doneBytes pre
  reads : Frame (UserState.Reads i) z.cpu.external m

variable {i p : Fin 16} {z a : PlatformState} {t acc : Addr} {k : Nat}
  {x y : View} {m m' : Ram} {pre rest : List Iovec}

theorem Cursor.bound (cur : Cursor i p z a t k acc m pre rest) : acc.toNat ≤ 16 * 4096 := by
  have n := cur.table.small
  rw [List.length_append] at n
  rw [cur.total]
  exact Nat.le_trans cur.full.bound (Nat.mul_le_mul_right _ (by omega))

theorem Cursor.start (table : Table z i rest) (packed : Packed m (t+64) rest)
    (count : Pipe.count m p = Pipe.count a.cpu.external p)
    (reads : Frame (UserState.Reads i) z.cpu.external m) :
    Cursor i p z a t 0 0 m [] rest :=
  ⟨table,packed,rfl,fun _ h => by contradiction,rfl,by simp [count,doneBytes],reads⟩

theorem Cursor.transport (cur : Cursor i p z a t k acc m pre rest)
    (env : Env i t x) (stack : Frame (Kept56 t) m m')
    (same : Pipe.count m' p = Pipe.count m p)
    (reads : Frame (UserState.Reads i) m m') : Cursor i p z a t k acc m' pre rest :=
  ⟨cur.table,cur.packed.frame cur.table.small env stack,cur.index,cur.full,cur.total,
    by rw [same,cur.count],cur.reads.trans reads⟩

theorem Cursor.focus (cur : Cursor i p z a t k acc m pre rest)
    (lt : k < z.cpu.GPR[2].toNat) :
    ∃ post, rest = pairAt m (t+64 + bump (16*k)) :: post := by
  have idx := cur.index
  rw [← cur.table.count] at lt
  cases rest with
  | nil =>
    rw [List.append_nil,idx] at lt
    exact False.elim (Nat.lt_irrefl _ lt)
  | cons head tail =>
    have hit := cur.packed k lt
    simp only [List.getElem_append_right (show pre.length ≤ k by omega),show k - pre.length = 0 by omega,
      List.getElem_cons_zero] at hit
    exact ⟨tail,by rw [hit]⟩

theorem Progress.full (pr : Progress x y p) (free : y.regs[0] ≠ Write.block)
    (positive : y.regs[0].msb = false) (ge : x.regs[1].toNat ≤ y.regs[0].toNat) :
    y.regs[0].toNat = x.regs[1].toNat ∧ x.regs[1].toNat ≤ 4096 ∧
    (Pipe.count y.ram p).toNat = (Pipe.count x.ram p).toNat + x.regs[1].toNat := by
  rcases pr with ⟨blocked | neg,_⟩ | ⟨le,change⟩
  · exact False.elim (free blocked)
  · exact absurd (positive.symm.trans neg) (by decide)
  unfold Write.count at le
  omega

theorem Cursor.advance
    (cur : Cursor i p z a t k acc x.ram pre ((x.regs[2],x.regs[1]) :: rest))
    (env : Env i t (view a)) (stack : Frame (Kept56 t) x.ram y.ram)
    (reads : Frame (UserState.Reads i) x.ram y.ram) (pr : Progress x y p)
    (free : y.regs[0] ≠ Write.block) (positive : y.regs[0].msb = false)
    (ge : x.regs[1].toNat ≤ y.regs[0].toNat) :
    Cursor i p z a t (k+1) (acc+y.regs[0]) y.ram (pre ++ [(x.regs[2],x.regs[1])]) rest := by
  obtain ⟨len,small,count⟩ := pr.full free positive ge
  have bound := cur.bound
  refine ⟨?_,?_,?_,cur.full.step small,?_,?_,cur.reads.trans reads⟩
  · rw [List.append_assoc,List.singleton_append]
    exact cur.table
  · rw [List.append_assoc,List.singleton_append]
    exact cur.packed.frame cur.table.small env stack
  · rw [List.length_append,cur.index,List.length_singleton]
  · rw [BitVec.toNat_add,len,doneBytes_step,← cur.total]
    exact Nat.mod_eq_of_lt (by omega)
  · rw [count,cur.count,doneBytes_step,Nat.add_assoc]

theorem Cursor.blocked (cur : Cursor i p z a t k acc x.ram pre rest)
    (pr : Progress x y p) (block : pick acc y.regs[0] = Write.block) :
    Pipe.count y.ram p = Pipe.count a.cpu.external p := by
  have bound := cur.bound
  have neu : acc ≠ Write.block := by
    intro eq
    rw [eq] at bound
    exact absurd bound (by decide)
  unfold pick at block
  split at block
  next eq =>
    rcases pr with ⟨_,same⟩ | ⟨le,_⟩
    · have total := cur.total
      rw [eq] at total
      rw [same]
      apply BitVec.eq_of_toNat_eq
      exact cur.count.trans (congrArg ((Pipe.count a.cpu.external p).toNat + ·) total.symm)
    · have small := Nat.le_trans le (Write.countBound _)
      rw [block] at small
      exact absurd small (by decide)
  next => exact False.elim (neu block)

theorem Cursor.add_ne_block (cur : Cursor i p z a t k acc x.ram pre rest)
    (pr : Progress x y p) (free : y.regs[0] ≠ Write.block)
    (positive : y.regs[0].msb = false) : acc + y.regs[0] ≠ Write.block := by
  have bound := cur.bound
  rcases pr with ⟨blocked | neg,_⟩ | ⟨le,_⟩
  · exact False.elim (free blocked)
  · exact absurd (positive.symm.trans neg) (by decide)
  have small := Nat.le_trans le (Write.countBound _)
  intro eq
  have value := congrArg BitVec.toNat eq
  rw [BitVec.toNat_add] at value
  change _ = 0x4000000000000000 at value
  omega

end Kernel.Proofs.Direct.ChildVector
