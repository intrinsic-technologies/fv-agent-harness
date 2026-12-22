import Kernel.Proofs.UserCopyRunCheck

namespace Kernel.Proofs.Direct.UserCopy.Leaf
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

noncomputable def highResult (m : Ram) (wr : Bool) (i : Fin 16) (va stop : Addr) : Addr :=
  if 0x104000000 < stop.toNat then largeResult m wr i va stop else pageResult false wr m i va stop

noncomputable def result (m : Ram) (wr : Bool) (i : Fin 16) (va stop : Addr) : Addr :=
  if va.toNat < 2^32 then largeResult m wr i va stop else highResult m wr i va stop

variable {va stop : Addr}

theorem check_high (m : Ram) (wr : Bool) (i : Fin 16)
    (lt : va.toNat < stop.toNat) (lo : ¬ va.toNat < 2^32) :
    ∃ n, ∀ {s ret x}, Request m wr i va stop s ret x →
      ∀ y, Selected s x y → y.pc = 0x207d13 →
        Cert n y (Access.Post s ret (highResult m wr i va stop) x) := by
  unfold highResult
  by_cases hi : 0x104000000 < stop.toNat
  · rw [ite_eq_left hi]
    obtain ⟨n,run⟩ := check_large m wr i lt
    refine ⟨3 + n,?_⟩
    intro s ret x h y a pc
    refine (choose pc a).bind ?_
    intro z p
    exact run h z p.1 (p.2.trans (ite_eq_left (by rw [h.last]; exact hi)))
  rw [ite_eq_right hi]
  have b := page_bounds (huge := false) (Nat.le_of_not_lt lo) lt (Nat.le_of_not_lt hi)
  obtain ⟨n,run⟩ := check_table m false wr i b
  refine ⟨3 + (9 + n),?_⟩
  intro s ret x h y a pc
  refine (choose pc a).bind ?_
  intro z p
  have next := p.2.trans (ite_eq_right (by rw [h.last]; exact hi))
  refine (small_table next p.1 h.index (h.layout p.1.toFixed)).bind ?_
  intro v t
  exact run h v t.1 t.2.1 t.2.2

theorem check_leaves (m : Ram) (wr : Bool) (i : Fin 16) (lt : va.toNat < stop.toNat) :
    ∃ n, ∀ {s ret x}, Request m wr i va stop s ret x →
      Cert n x (Access.Post s ret (result m wr i va stop) x) := by
  unfold result
  by_cases lo : va.toNat < 2^32
  · rw [ite_eq_left lo]
    obtain ⟨n,run⟩ := check_large m wr i lt
    refine ⟨6 + n,?_⟩
    intro s ret x h
    refine (enter h.toCaller).bind ?_
    intro z p
    exact run h z p.1 (p.2.trans (ite_eq_left (by rw [h.start]; exact lo)))
  rw [ite_eq_right lo]
  obtain ⟨n,run⟩ := check_high m wr i lt lo
  refine ⟨6 + n,?_⟩
  intro s ret x h
  refine (enter h.toCaller).bind ?_
  intro z p
  exact run h z p.1 (p.2.trans (ite_eq_right (by rw [h.start]; exact lo)))

def Allowed (m : Ram) (wr : Bool) (i : Fin 16) (va stop : Addr) : Prop :=
  (origin false ≤ va.toNat ∧ stop.toNat ≤ limit false ∧
    Permitted false wr m i (page false va) stop) ∨
  (origin true ≤ va.toNat ∧ stop.toNat ≤ (cap i).toNat ∧
    Permitted true wr m i (page true va) stop)

open Classical in
theorem result_eq (m : Ram) (wr : Bool) (i : Fin 16) (lt : va.toNat < stop.toNat) :
    result m wr i va stop = if Allowed m wr i va stop then 0 else fault := by
  unfold result highResult largeResult pageResult Allowed
  have small : origin false = 2^32 := rfl
  have large : origin true = 0x200000000 := rfl
  have endpt : limit false = 0x104000000 := rfl
  rw [small,large,endpt]
  split <;> grind

end Kernel.Proofs.Direct.UserCopy.Leaf
