import Kernel.Proofs.IngressRunBits
import Kernel.Spec.Guarantees.Arrivals

namespace Kernel.Proofs.Direct.IngressFilter
open Kernel.Spec.PacketFilter Kernel.Spec.Guarantees
set_option autoImplicit false
set_option maxRecDepth 4096

variable {cfg : FilterConfig} {f g : ByteArray}
  {source other : Nat → Option ByteArray} {input : Nat → Kernel.Spec.Ena.Input}
  {k : Nat}

def decision (complete ok : Bool) : BitVec 32 :=
  (if complete then 1 else 0) &&& (if ok then 1 else 0)

theorem decision_one (complete ok : Bool) :
    decision complete ok ≠ 0 ↔ complete = true ∧ ok = true := by
  cases complete <;> cases ok <;> decide

theorem paired_arrival
    (handling : SameRxHandling (allowedIngressFrame cfg) input source other)
    (left : source k = some f) (right : other k = some g) :
    run cfg f = run cfg g ∧ ((run cfg f).1 = true → f = g) := by
  have h := handling.1 k
  rw [left,right] at h
  rcases h with ⟨sz,rfl | fail⟩
  · exact ⟨rfl,fun _ => rfl⟩
  · exact ⟨rejected cfg sz fail.1 fail.2,fun ok => by
      rw [run_valid,fail.1] at ok
      contradiction⟩

theorem paired_decision
    (handling : SameRxHandling (allowedIngressFrame cfg) input source other)
    (complete : Bool) (size : f.size = g.size)
    (origin : complete = true → ∃ j, source j = some f ∧ other j = some g) :
    (run cfg f).2 = (run cfg g).2 ∧
    decision complete (run cfg f).1 = decision complete (run cfg g).1 ∧
    (decision complete (run cfg f).1 ≠ 0 → f = g ∧ allowedIngressFrame cfg f = true) := by
  refine ⟨run_public cfg size,?_,?_⟩
  · cases complete with
    | false => simp [decision]
    | true =>
      obtain ⟨_,left,right⟩ := origin rfl
      rw [(paired_arrival handling left right).1]
  · intro takeCopy
    obtain ⟨whole,ok⟩ := (decision_one _ _).mp takeCopy
    obtain ⟨_,left,right⟩ := origin whole
    exact ⟨(paired_arrival handling left right).2 ok,(run_valid cfg f).symm.trans ok⟩

end Kernel.Proofs.Direct.IngressFilter
