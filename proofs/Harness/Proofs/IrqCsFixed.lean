import Harness.Proofs.IrqCsRules

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.Low.Irq.CsRefresh
open Lean.Order X86 X86.Machine X86.Runtime X86.Helpers
open PartialStable

variable {ε α : Type}

private theorem flatSome {x : α} {y : Option α} (h : some x ⊑ y) : y = some x := by
  cases h
  rfl

theorem admissibleStable :
    admissible (fun m : PartialSpecM ε ICpu α => PartialStable m) := by
  intro c hc good rev s z rel r t src
  let goal := ∃ u, (CCPO.csup hc).run z = some (r, u) ∧ Aligned (orient rev t u) (orient rev u t)
  let R := Option (Except (Runtime.Error ε) α × ICpu)
  have adm : admissible (fun m : ICpu → R => m s = some (r,t) → goal) :=
    admissible_apply (fun (_ : ICpu) (x : R) => x = some (r,t) → goal) s
      (Option.admissible_eq_some _ _)
  refine adm c hc ?_ src
  intro m hm eq
  obtain ⟨u, out, pair⟩ := good m hm rev s z rel r t eq
  have le : m z ⊑ (CCPO.csup hc).run z := le_csup hc hm _
  change m z = _ at out
  rw [out] at le
  exact ⟨u, flatSome le, pair⟩

theorem partialLoop (body : Unit → α → PartialSpecM ε ICpu (ForInStep α))
    (h : ∀ i, PartialStable (body () i)) :
    ∀ i, PartialStable (PartialLoop.forIn i body) := by
  refine PartialLoop.forIn.fixpoint_induct body (fun k => ∀ i, PartialStable (k i))
    (admissible_pi_apply (fun _ m => PartialStable m) (fun _ => admissibleStable)) ?_
  intro k ih i
  refine PartialStable.bind (h i) fun r => ?_
  cases r with
  | done x => exact ret x
  | yield x => exact ih x

set_option maxHeartbeats 1000000 in

theorem handleException
    [Get_CPUID_Value.Binding Kernel.Spec.Uart.Bus] [Handle_Vectored_Event.Semantics Kernel.Spec.Uart.Bus]
    [Accelerate (Is_64Bit_Code_Segment.source (σ := Kernel.Spec.Uart.Bus))]
    (cpu : Stable CPUID_LAM)
    (mode : Stable In_64Bit_Mode)
    (canon : ∀ x, Stable (Set_Canonical_Wrt_Paging_Mode x))
    (multiple : ∀ x y, Stable (Handle_Multiple_Exceptions x y))
    (event : ∀ v e ip, Stable
      (Handle_Vectored_Event.interpreted .Hardware_Exception v e ip)) :
    ∀ v la e, PartialStable (Handle_Exception v la e) := by
  refine Handle_Exception.fixpoint_induct
    (fun k => ∀ v la e, PartialStable (k v la e))
    (admissible_pi_apply _ (fun _ => admissible_pi_apply _ (fun _ =>
      admissible_pi_apply _ (fun _ => admissibleStable)))) ?_
  intro k ih v la e
  dsimp only
  repeat' first
    | (with_reducible apply PartialStable.inspect) <;> first | (intros; rfl) | intros
    | with_reducible apply PartialStable.bind <;> intros
    | with_reducible apply PartialStable.handle <;> intros
    | with_reducible apply PartialStable.branch <;> intros
    | with_reducible apply PartialStable.lift
    | with_reducible exact PartialStable.check _
    | with_reducible exact PartialStable.ret _
    | with_reducible exact PartialStable.fail _
    | with_reducible exact ih _ _ _
    | with_reducible exact cpu
    | with_reducible exact mode
    | with_reducible exact canon _
    | with_reducible exact multiple _ _
    | with_reducible exact event _ _ _
    | rfl
    | exact fun _ _ _ _ => rfl
    | exact Stable.frame (fun _ _ => rfl) (fun _ => rfl)
    | split

namespace PartialStable

theorem loop (i : α) (body : Unit → α → PartialSpecM ε ICpu (ForInStep α))
    (h : ∀ b, PartialStable (body () b)) :
    PartialStable (forIn PartialLoop.mk i body) :=
  partialLoop body h i

end PartialStable

end JobChannel.HTTPS.Agent.Low.Irq.CsRefresh
