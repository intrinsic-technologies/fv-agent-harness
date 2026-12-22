import Kernel.Proofs.ProcessLaunchRow
import Kernel.Proofs.ProcessLaunchHeaders

namespace Kernel.Proofs.Direct.ProcRecovery.Load
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open UserMap Kernel.Proofs.KernelObjects.ElfLoader Kernel.Spec.Elf
open Kernel.Spec.Guarantees ProcessLaunch
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

variable {i : Fin 16} {s src info : Addr} {x y z u : View}
  {w : InitialWorld} {D : Addr → Prop} {r : RoleLoader.Role} {j n : Nat}
  {m t a b : Ram} {elf : ByteArray}

def PrefixBytes (elf : ByteArray) (i : Fin 16) (m : Ram) (j : Nat) : Prop :=
  ∀ k < j, ∀ va : Addr, ProcessView.covers (parsePhdr elf k) va.toNat →
    (∀ l, k < l → l < j → ¬ ProcessView.covers (parsePhdr elf l) va.toNat) →
    Mapped m i va ∧ peek m (physical i va) = some (RowValue elf k va)

theorem PrefixBytes.skip (h : PrefixBytes elf i m j)
    (table : TableBytes m elf) (hj : j < elfPhCount elf) (no : phType m (phAt j) ≠ 1) :
    PrefixBytes elf i m (j+1) := by
  intro k hk va hit last
  by_cases same : k = j
  · subst k
    apply False.elim
    apply no
    apply BitVec.eq_of_toNat_eq
    rw [(table.fields hj).1]
    exact beq_iff_eq.mp hit.1
  · exact h k (by omega) va hit fun l hl bound => last l hl (by omega)

theorem PrefixBytes.advance (h : PrefixBytes elf i m j)
    (headers : Headers m info elf) (hj : j < elfPhCount elf)
    (load : phType m (phAt j) = 1) (tree : UserState.Tree a i)
    (rows : ValidatedPhdrs m (elfPhCount elf) (elfSrcSize m src))
    (delta : Delta i s m (nextTable i m j a) t)
    (writes : RowBytes elf j i m t) :
    PrefixBytes elf i t (j+1) := by
  intro k hk va hit last
  have bounds := limits headers.valid (j := k) (by omega) hit
  have sm : Small va := ⟨bounds.1,by omega⟩
  have value := writes va bounds.1 bounds.2
  by_cases same : k = j
  · subst k
    have covered := (headers.contains hj va).mpr hit
    have found := ((nextCovers tree rows hj).2 va covered).2
    refine ⟨found.frame sm (delta.tables.mono fun p hp =>
      .inl (UserState.pages_area i p hp)),?_⟩
    rw [ite_eq_left hit.2] at value
    exact value
  · have old := h k (by omega) va hit fun l hl bound => last l hl (by omega)
    have kind : (parsePhdr elf j).isLoad = true := by
      rw [Elf64Phdr.isLoad,beq_iff_eq,← (headers.table.fields hj).1,load]
      rfl
    have excluded := last j (by omega) (by omega)
    rw [ite_eq_right (fun span => excluded ⟨kind,span⟩)] at value
    exact ⟨delta.prior va sm old.1,(value old.1).trans old.2⟩

theorem selectBytes (hw : valid w) (h : Caller i s src info x)
    (p : RowInput w r i s src info a y.ram) (sel : Selected i s info j y z)
    (rows : ValidatedPhdrs y.ram (elfPhCount (r.bytes w)) (elfSrcSize y.ram src))
    (headers : Headers y.ram info (r.bytes w)) (hi : j < elfPhCount (r.bytes w))
    (tree : UserState.Tree a i) (bytes : PrefixBytes (r.bytes w) i y.ram j)
    (body : CopyBody w D r i s src j y.ram) :
    HighCert.PublicTrack w D (journal i)
      (if phType y.ram (phAt j) = 1 then segmentCost i y.ram j a else 0) z
      (fun u => Bottom i s info j u ∧ Delta i s y.ram (nextTable i y.ram j a) u.ram ∧
        PrefixBytes (r.bytes w) i u.ram (j+1)) := by
  by_cases load : phType y.ram (phAt j) = 1
  · rw [ite_eq_left load]
    refine (loadRow hw h p sel (Nat.lt_of_lt_of_le hi rows.2.1) load
      ((rows.2.2 j hi).2.2 load) headers.table hi body).weaken ?_
    rintro u ⟨bottom,change,writes⟩
    have done : Delta i s y.ram (nextTable i y.ram j a) u.ram := by
      rw [nextTable,ite_eq_left load]
      exact change
    exact ⟨bottom,done,bytes.advance headers hi load tree rows done writes⟩
  · rw [ite_eq_right load]
    refine .done ⟨sel.skip load,?_⟩
    rw [sel.mem,nextTable,ite_eq_right load]
    exact ⟨⟨p.space,Frame.refl _,p.tables,id,fun _ _ => id⟩,
      bytes.skip headers.table hi load⟩

end Kernel.Proofs.Direct.ProcRecovery.Load
