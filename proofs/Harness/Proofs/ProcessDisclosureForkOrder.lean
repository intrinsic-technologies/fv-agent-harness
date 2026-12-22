import Harness.Proofs.ProcessDisclosureHolders

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 600000
set_option backward.isDefEq.lazyWhnfCore true
namespace Harness.Proofs.ProcessDisclosure.Capture
open Harness.Spec.Headline
open Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.ProcessView (Call User pid)
open JobChannel.HTTPS.Agent
open Harness.Spec.Runtime

attribute [local irreducible] Harness.Spec.Runtime.Run.state

def IssuedFork (r : KernelRun) (p : Fin 16) (i t : Nat) : Prop :=
  Call large r.state p i ∧ (r.state i).cpu.GPR[0] = 22 ∧
    ProcessView.Files.Applied r.state i t ∧ 0 < (r.state t).cpu.GPR[0].toInt

def ForkOrder (r : KernelRun) (k n : Nat) : Prop :=
  ∀ j q, j ≤ k+n → User r.state j q → ∀ p i t p' i' t',
    k ≤ i → i < i' → t < j → t' < j → IssuedFork r p i t → IssuedFork r p' i' t' →
      (r.state t).cpu.GPR[0].toNat < (r.state t').cpu.GPR[0].toNat

variable {r : KernelRun} {k n j i t : Nat} {p q : Fin 16}

theorem ForkOrder.parent (order : ForkOrder r k n)
    (image : ToolIO.ToolsImage r k j q) (hi : j ≤ k+n)
    (user : User r.state j q) (big : 3 ≤ q.val) (lo : k ≤ i)
    (lt : t < j) (origin : IssuedFork r p i t)
    (id : (r.state t).cpu.GPR[0].toNat = (pid r.state j q).toNat) : p = 1 := by
  rcases image with rfl | ⟨_,⟨h,u,low,before,entry,nr,ap,code⟩,_⟩
  · exact ((by decide : ¬ 3 ≤ (1 : Fin 16).val) big).elim
  have eq := id.trans code.symm
  have positive := origin.2.2.2
  rw [BitVec.eq_of_toNat_eq eq] at positive
  have second : IssuedFork r 1 h u := ⟨entry,nr,ap,positive⟩
  rcases Nat.lt_trichotomy i h with earlier | rfl | later
  · exact (Nat.ne_of_lt (order j q hi user p i t 1 h u lo earlier lt before origin second) eq).elim
  · exact Option.some.inj (origin.1.2.1.symm.trans entry.2.1)
  · exact (Nat.ne_of_lt (order j q hi user 1 h u p i t low later before lt second origin) eq.symm).elim

end Harness.Proofs.ProcessDisclosure.Capture
