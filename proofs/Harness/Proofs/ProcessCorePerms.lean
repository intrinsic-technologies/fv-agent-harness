import Harness.Proofs.ProcessCoreOperand
import Harness.Proofs.Broker.SlotModel

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000

namespace JobChannel.Controller.Compiled

open X86.Machine X86Proofs JobChannel.Startup JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

variable {home : Window.Home} {live : Window.Present} {s : Virtual.Cpu home live}
  {off n : Nat} {a : BitVec 64}

private theorem present (hit : (PhysicalMemory.read s.external a).isSome) :
    Window.IsMapped live a.toNat := by
  change (((Window.view home live).vaToPa a).bind (fun pa => s.external.ram[pa]?)).isSome at hit
  cases hv : (Window.view home live).vaToPa a with
  | none => rw [hv] at hit; cases hit
  | some pa => exact (Window.translates.mp hv).1

theorem Access.perms (h : Access off s) (eq : operandAt off s = some (a,n))
    (pos : 0 < n) (small : n ≤ 64) : DataReadable s a n ∧ DataWritable s a n := by
  have all := h a n eq
  have first := all 0 pos
  rw [show a + BitVec.ofNat 64 0 = a from BitVec.add_zero a] at first
  have bound := (present (s := s) first).2.1
  have := Window.limits
  have span : Window.Span live a.toNat n := by
    intro i hi
    have m := present (s := s) (all i hi)
    have len : i < 2^64 := by omega
    have top : a.toNat + i < 2^64 := by omega
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt len,
      Nat.mod_eq_of_lt top] at m
    exact m
  refine Slot3.perms ⟨span,all⟩ ?_
  have last := (span (n-1) (by omega)).2.1
  unfold Virtual.ceiling
  omega

end JobChannel.Controller.Compiled
