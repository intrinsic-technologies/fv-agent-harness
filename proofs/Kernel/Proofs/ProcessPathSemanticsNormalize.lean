import Kernel.Proofs.ProcessPathSemantics

namespace Kernel.Proofs.Direct.ProcessPath
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees.ProcessView.Files Kernel.Proofs.KernelObjects.Ramfs
open SlotModel.FsRun.Resolve
set_option autoImplicit false
set_option maxHeartbeats 400000

def advance (base : Path) (name : List UInt8) : Path :=
  if name = [] ∨ name = [46] then base
  else if name = [46,46] then base.reverse.tail.reverse else base ++ [name]

theorem normalized_empty (base : Path) : normalized base [] = base := by
  simp [normalized]

theorem normalized_slash (base : Path) (raw : List UInt8) :
    normalized base (47 :: raw) = normalized base raw := by
  simp [normalized,List.splitOn_cons_eq_ite_modifyHead]

theorem normalized_part (base : Path) (name rest : List UInt8)
    (clean : 47 ∉ name) (stop : rest = [] ∨ ∃ tail, rest = 47 :: tail) :
    normalized base (name ++ rest) = normalized (advance base name) rest := by
  rcases stop with rfl | ⟨tail,rfl⟩
  · rw [normalized_empty,List.append_nil,normalized,List.splitOn_eq_singleton clean,
      List.foldl_cons,List.foldl_nil,advance]
    by_cases d : name = [] ∨ name = [46]
    · rw [ite_eq_left d,ite_eq_left d,List.reverse_reverse]
    rw [ite_eq_right d,ite_eq_right d]
    split <;> simp
  · rw [normalized_slash,normalized,normalized,List.splitOn_append_cons_self_of_not_mem clean,
      List.foldl_cons]
    unfold advance
    by_cases d : name = [] ∨ name = [46]
    · rw [ite_eq_left d,ite_eq_left d]
    rw [ite_eq_right d,ite_eq_right d]
    split <;> simp

structure Raw (m : Ram) (a : Addr) (raw : List UInt8) : Prop where
  clean : 0 ∉ raw
  bytes : ∀ l (h : l < raw.length), memLoad m (a+bump l) 8 = raw[l].toBitVec

variable {m : Ram} {a : Addr} {raw : List UInt8} {k r n : Nat}

theorem Raw.slashes (h : Raw m a raw) (sl : Slashes m a k r) (le : r ≤ raw.length)
    (base : Path) : normalized base (raw.drop k) = normalized base (raw.drop r) := by
  suffices ∀ fuel, r ≤ k+fuel →
      normalized base (raw.drop k) = normalized base (raw.drop r) from this r (by omega)
  intro fuel
  induction fuel generalizing k with
  | zero =>
    intro bound
    rw [show k = r by have := sl.le; omega]
  | succ fuel ih =>
    intro bound
    by_cases e : k = r
    · rw [e]
    have lt : k < r := by have := sl.le; omega
    have short : k < raw.length := by omega
    have byte : raw[k] = 47 :=
      UInt8.toBitVec_inj.mp ((h.bytes k short).symm.trans (sl.run k (Nat.le_refl _) lt))
    rw [List.drop_eq_getElem_cons short,byte,normalized_slash,ih (sl.tail lt) (by omega)]

def part (raw : List UInt8) (r n : Nat) := (raw.drop r).take n

theorem part_length (le : r+n ≤ raw.length) : (part raw r n).length = n := by
  rw [part,List.length_take,List.length_drop,Nat.min_eq_left (by omega)]

theorem Raw.part_byte (h : Raw m a raw) (l : Nat) (hl : l < (part raw r n).length) :
    memLoad m (a+bump (r+l)) 8 = (part raw r n)[l].toBitVec := by
  have lt : r+l < raw.length := by simp only [part,List.length_take,List.length_drop] at hl; omega
  rw [h.bytes _ lt]
  simp only [part,List.getElem_take,List.getElem_drop]

theorem Raw.component (h : Raw m a raw) (comp : Component m a r n) (le : r+n ≤ raw.length)
    (base : Path) :
    normalized base (raw.drop r) = normalized (advance base (part raw r n)) (raw.drop (r+n)) := by
  have split : part raw r n ++ raw.drop (r+n) = raw.drop r := by
    rw [part,← List.drop_drop,List.take_append_drop]
  have clean : 47 ∉ part raw r n := by
    intro mem
    obtain ⟨l,hl,letter⟩ := List.mem_iff_getElem.mp mem
    apply (comp.bytes l (by rw [part_length le] at hl; exact hl)).2
    exact (h.part_byte l hl).trans (congrArg UInt8.toBitVec letter)
  have stop : raw.drop (r+n) = [] ∨ ∃ tail, raw.drop (r+n) = 47 :: tail := by
    rcases Nat.eq_or_lt_of_le le with eq | lt
    · left; rw [eq,List.drop_length]
    · right
      have last : raw[r+n] = 47 := by
        rcases comp.endByte with zero | slash
        · have c : raw[r+n] = 0 := UInt8.toBitVec_inj.mp ((h.bytes _ lt).symm.trans zero)
          exact (h.clean (c ▸ List.getElem_mem (l := raw) lt)).elim
        exact UInt8.toBitVec_inj.mp ((h.bytes _ lt).symm.trans slash)
      exact ⟨raw.drop (r+n+1),by rw [List.drop_eq_getElem_cons lt,last]⟩
  exact (congrArg (normalized base) split.symm).trans (normalized_part _ _ _ clean stop)

theorem parentAt {base : Path} {u : Inode} (links : Links m) (h : AtPath m base u) :
    ∃ p : Inode, p.val = (inoParent m u.val).toNat ∧ AtPath m base.reverse.tail.reverse p := by
  cases h with
  | root =>
    refine ⟨0,?_,.root⟩
    change 0 = (inoParent m 0).toNat
    rw [links.root]; rfl
  | child prior _ _ _ _ up =>
    rw [ProcessFiles.parent_read] at up
    exact ⟨_,up.symm,by simpa using prior⟩

end Kernel.Proofs.Direct.ProcessPath
