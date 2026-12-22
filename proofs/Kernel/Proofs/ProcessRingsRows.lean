import Kernel.Proofs.ByteFrame

set_option autoImplicit false
namespace Kernel.Proofs.Direct

def BootRow (q : Fin 4) (p : Addr) : Prop := Window (0x212960 + 4120 * q.val + 12) 4108 p

def BootRows (p : Addr) : Prop := ∃ q : Fin 4, BootRow q p

theorem BootRow.bounds {q : Fin 4} {p : Addr} (h : BootRow q p) :
    0x21296c ≤ p.toNat ∧ p.toNat < 0x216a20 := by
  have := q.isLt
  unfold BootRow Window at h
  omega

theorem BootRows.bounds {p : Addr} (h : BootRows p) :
    0x21296c ≤ p.toNat ∧ p.toNat < 0x216a20 := by
  obtain ⟨q,h⟩ := h
  exact h.bounds

def SlotModel.SysTransition.NonRow (K : Addr → Prop) (p : Addr) : Prop :=
  K p ∧ ¬ BootRows p

end Kernel.Proofs.Direct
