import Kernel.Proofs.ProcRecoveryLoadCoverage

namespace Kernel.Proofs.Direct.ProcRecovery.Load
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.PageTable
open UserMap Kernel.Proofs.KernelObjects.ElfLoader
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

variable {i : Fin 16} {va page stop : Addr} {a : Ram}

theorem updateEmpty (sm : Small va) (pa : Small page)
    (old : WordAt a (pte i va) 0) (sep : va.toNat / 4096 ≠ page.toNat / 4096) :
    WordAt (updatedTable i page a) (pte i va) 0 := by
  unfold updatedTable
  split
  · apply WordAt.past old
    have v := sm.pte_nat i
    have p := pa.pte_nat i
    have bound := SlotMap.table_geometry i (p := 0) (by decide)
    unfold Small at sm pa
    unfold Separate
    omega
  · exact old

theorem growEmpty (sm : Small va) (p : Page page stop)
    (old : WordAt a (pte i va) 0)
    (out : va.toNat / 4096 < page.toNat / 4096 ∨ stop.toNat ≤ va.toNat / 4096 * 4096)
    (k : Nat) (eq : pagesLeft page stop = k) :
    WordAt (grow i k page a) (pte i va) 0 := by
  induction k generalizing page a with
  | zero => exact old
  | succ k ih =>
    rw [grow]
    have first := updateEmpty sm p.small old (by have := p.more; have := p.aligned; omega)
    have rest : pagesLeft (page+4096) stop = k := by have := p.left; omega
    by_cases more : (page+4096).toNat < stop.toNat
    · apply ih (p.next more) first _ rest
      have := p.increment
      omega
    · have last : k = 0 := by unfold pagesLeft at rest; omega
      rw [last,grow]
      exact first

variable {m : Ram} {size s src info : Addr} {j n : Nat} {x y : View}

private theorem pageNumber (v : Addr) :
    (v &&& (0xfffffffffffff000 : Addr)).toNat / 4096 = v.toNat / 4096 := by
  rw [bv64_and_page_mask]
  bv_omega

theorem nextEmpty (sm : Small va) (old : WordAt a (pte i va) 0)
    (rows : ValidatedPhdrs m n size) (hi : j < n)
    (miss : ∀ v, Contains m j v → v.toNat / 4096 ≠ va.toNat / 4096) :
    WordAt (nextTable i m j a) (pte i va) 0 := by
  unfold nextTable
  split
  · rename_i load
    have valid := (rows.2.2 j hi).2.2 load
    have p := firstValid (j := j) valid
    refine growEmpty sm p old ?_ _ rfl
    obtain ⟨_,pos,_,_,lo,hi,sz⟩ := valid
    have more : (phVa m (phAt j)).toNat < (Check.endVal m (phAt j)).toNat := by
      have endEq := (va_page_start_bounds pos lo hi sz).2.2.2.1
      unfold Check.endVal phAt
      rw [endEq]
      omega
    have mask : (firstPage m j).toNat / 4096 = (phVa m (phAt j)).toNat / 4096 := pageNumber _
    rw [mask]
    by_cases lower : va.toNat / 4096 < (phVa m (phAt j)).toNat / 4096
    · exact .inl lower
    right
    by_cases later : (Check.endVal m (phAt j)).toNat ≤ va.toNat / 4096 * 4096
    · exact later
    let z := max (phVa m (phAt j)).toNat (va.toNat / 4096 * 4096)
    have nz : (BitVec.ofNat 64 z).toNat = z := addr_nat (by unfold z; omega)
    apply False.elim
    apply miss (BitVec.ofNat 64 z)
    · refine ⟨load, ?_, ?_⟩ <;> rw [nz] <;> unfold z <;> omega
    · rw [nz]
      unfold z
      omega
  · exact old

theorem rowsEmpty (sm : Small va) (old : WordAt a (pte i va) 0)
    (rows : ValidatedPhdrs m n size)
    (miss : ∀ l, j ≤ l → l < n → ∀ v, Contains m l v → v.toNat / 4096 ≠ va.toNat / 4096)
    (k : Nat) (endRow : j+k = n) :
    WordAt (finalTable i m k j a) (pte i va) 0 := by
  induction k generalizing j a with
  | zero => exact old
  | succ k ih =>
    rw [finalTable]
    refine ih (j := j+1) (nextEmpty sm old rows (j := j) (by omega)
      (miss j (by omega) (by omega))) ?_ (by omega)
    exact fun l h hi => miss l (by omega) hi

theorem BootPost.empty (post : BootPost i s info x y) (h : Caller i s src info x)
    (sm : Small va) (old : WordAt x.ram (pte i va) 0)
    (miss : ∀ j, j < headerCount x.ram info →
      ∀ v, Contains x.ram j v → v.toNat / 4096 ≠ va.toNat / 4096) :
    WordAt y.ram (pte i va) 0 := by
  have zero := rowsEmpty sm old h.headerRows.1 (j := 0)
    (fun l _ => miss l) _ (Nat.zero_add _)
  exact zero.frame (post.tables.mono fun p hp => .inl (UserState.pages_area i p hp))
    (SlotInit.cell_inside i (p := 3+(dir va).val)
      (by have := sm.dir_lt; omega) (idx va)).byte

end Kernel.Proofs.Direct.ProcRecovery.Load
