import Harness.Proofs.ProcessCoreFlags

set_option autoImplicit false
namespace JobChannel.Controller.Compiled

private theorem zero_after (a : Array Nat) {off : Nat} (sz : a.size = 198)
    (lo : 3168 ≤ off) : (a[off/16]?.getD 0 >>> (12 * (off%16))) % 16 = 0 := by
  rw [Array.getElem?_eq_none (by omega : a.size ≤ off/16)]
  simp [Nat.shiftRight_eq_div_pow]

theorem width_lt {off : Nat} (h : width off ≠ 0) : off < 3168 := by
  apply Nat.lt_of_not_ge
  intro lo
  apply h
  unfold width
  apply zero_after (off := off)
  · rfl
  · exact lo

end JobChannel.Controller.Compiled
