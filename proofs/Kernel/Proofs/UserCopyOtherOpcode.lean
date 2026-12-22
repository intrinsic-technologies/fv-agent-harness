import Kernel.Proofs.UserCopyOther

namespace Kernel.Proofs.Direct.CopyGuard
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000

theorem testOfFirst {pc : Addr} {b : UInt8} {rest : List UInt8} (enc : Encoded pc (b :: rest))
    (hb : b ≠ 0x55) :
    (((pc == 0x205b90 || pc == 0x208280) || pc == 0x205970) || pc == 0x205db0) = false := by
  cases h : (((pc == 0x205b90 || pc == 0x208280) || pc == 0x205970) || pc == 0x205db0)
  · rfl
  · exfalso
    have first := congrArg List.head? enc.2.2
    rw [List.length_cons,List.range_succ_eq_map,List.map_cons] at first
    simp only [List.head?_cons,Option.some.injEq] at first
    simp only [Bool.or_eq_true,beq_iff_eq] at h
    rcases h with ((rfl | rfl) | rfl) | rfl <;> exact hb (first.symm.trans (by decide +kernel))

theorem awayOfFirst {pc : Addr} {b : UInt8} {rest : List UInt8} (enc : Encoded pc (b :: rest))
    (hb : b ≠ 0x55) : Away pc := by
  have absent := testOfFirst enc hb
  refine ⟨?_,?_,?_,?_⟩ <;> intro hit <;> subst pc <;> revert absent <;> decide

end Kernel.Proofs.Direct.CopyGuard
