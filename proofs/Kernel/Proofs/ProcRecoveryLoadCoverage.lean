import Kernel.Proofs.ProcRecoveryLoadPublic

namespace Kernel.Proofs.Direct.ProcRecovery.Load
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.PageTable
open UserMap Kernel.Proofs.KernelObjects.ElfLoader
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

structure Extends (i : Fin 16) (m t : Ram) : Prop where
  tree : UserState.Tree t i
  prior : ∀ va, Small va → Mapped m i va → Mapped t i va

def Contains (m : Ram) (j : Nat) (va : Addr) :=
  phType m (phAt j) = 1 ∧ (phVa m (phAt j)).toNat ≤ va.toNat ∧
    va.toNat < (Check.endVal m (phAt j)).toNat

variable {i : Fin 16} {page stop size va s src info : Addr} {m t a b : Ram}
  {n j k l : Nat} {x y : View}

theorem Extends.trans (h : Extends i a b) (g : Extends i b t) : Extends i a t :=
  ⟨g.tree,fun v sm prev => g.prior v sm (h.prior v sm prev)⟩

theorem updateCovers (tree : UserState.Tree a i) (sm : Small page) :
    Extends i a (updatedTable i page a) ∧ Mapped (updatedTable i page a) i page := by
  unfold updatedTable
  split
  · refine ⟨⟨?_,fun _ small prev => prev.install small sm⟩,WordAt.write _ _ _⟩
    have := sm.dir_lt
    unfold insertPage pte frameBase
    apply tree.write (by omega)
    rw [UserState.Word,ite_eq_right (by omega)]
    right
    rw [ite_eq_left (by omega),Nat.add_sub_cancel_left]
  · rename_i present
    refine ⟨⟨tree,fun _ _ => id⟩,?_⟩
    rcases tree.leaf4K (dir page) (idx page) sm.dir_lt with empty | full
    · exact False.elim (present empty.read)
    · exact full

theorem growCovers (tree : UserState.Tree a i) (p : Page page stop)
    (k : Nat) (eq : pagesLeft page stop = k) :
    Extends i a (grow i k page a) ∧
      ∀ v : Addr, page.toNat ≤ v.toNat → v.toNat < stop.toNat →
        Mapped (grow i k page a) i v := by
  induction k generalizing page a with
  | zero => have := p.left; omega
  | succ k ih =>
    rw [grow]
    obtain ⟨change,first⟩ := updateCovers tree p.small
    have rest : pagesLeft (page+4096) stop = k := by have := p.left; omega
    by_cases more : (page+4096).toNat < stop.toNat
    · obtain ⟨tail,later⟩ := ih change.tree (p.next more) rest
      refine ⟨change.trans tail,?_⟩
      intro v lo hi
      by_cases early : v.toNat < (page+4096).toNat
      · have small : Small v := ⟨Nat.le_trans p.low lo,by have := p.high; omega⟩
        exact tail.prior v small (p.covers first lo early)
      · exact later v (by omega) hi
    · have last : k = 0 := by unfold pagesLeft at rest; omega
      rw [last,grow]
      exact ⟨change,fun _ lo hi => p.covers first lo (by omega)⟩

theorem nextCovers (tree : UserState.Tree a i)
    (rows : ValidatedPhdrs m n size) (hi : j < n) :
    Extends i a (nextTable i m j a) ∧
      ∀ v, Contains m j v → Small v ∧ Mapped (nextTable i m j a) i v := by
  unfold nextTable
  split
  · rename_i load
    have valid := (rows.2.2 j hi).2.2 load
    have page := firstValid (j := j) valid
    obtain ⟨change,all⟩ := growCovers tree page (pageCount m j) rfl
    refine ⟨change,?_⟩
    rintro v ⟨_,lo,upper⟩
    obtain ⟨_,pos,_,_,low,high,sz⟩ := valid
    have lower : (firstPage m j).toNat ≤ v.toNat :=
      Nat.le_trans (va_page_start_bounds pos low high sz).2.2.1 lo
    exact ⟨⟨Nat.le_trans page.low lower,by have := page.high; omega⟩,all v lower upper⟩
  · rename_i skip
    exact ⟨⟨tree,fun _ _ => id⟩,fun _ h => False.elim (skip h.1)⟩

theorem rowsCover (tree : UserState.Tree a i) (rows : ValidatedPhdrs m n size)
    (k : Nat) (endRow : j+k = n) :
    Extends i a (finalTable i m k j a) ∧
      ∀ l, j ≤ l → l < n → ∀ v, Contains m l v →
        Small v ∧ Mapped (finalTable i m k j a) i v := by
  induction k generalizing j a with
  | zero =>
    rw [finalTable]
    exact ⟨⟨tree,fun _ _ => id⟩,fun _ _ _ => by omega⟩
  | succ k ih =>
    rw [finalTable]
    obtain ⟨change,first⟩ := nextCovers (j := j) tree rows (by omega)
    obtain ⟨tail,later⟩ := ih (j := j+1) change.tree (by omega)
    refine ⟨change.trans tail,?_⟩
    intro l lo hi v hit
    by_cases same : l = j
    · subst l
      obtain ⟨small,curr⟩ := first v hit
      exact ⟨small,tail.prior v small curr⟩
    · exact later l (by omega) hi v hit

theorem BootPost.segment (post : BootPost i s info x y) (h : Caller i s src info x)
    (hi : j < headerCount x.ram info) (hit : Contains x.ram j va) :
    Small va ∧ Mapped y.ram i va := by
  have rows := h.headerRows.1
  obtain ⟨sm,mapped⟩ := (rowsCover (j := 0) h.tree rows _ (Nat.zero_add _)).2
    j (Nat.zero_le _) hi va hit
  exact ⟨sm,mapped.frame sm (post.tables.mono fun p hp => .inl (UserState.pages_area i p hp))⟩

end Kernel.Proofs.Direct.ProcRecovery.Load
