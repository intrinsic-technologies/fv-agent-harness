import Harness.Proofs.SpecSupport.Images.Service
import Harness.Proofs.ProcessTransportCursorSites

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

namespace Harness.Proofs.ProcessScrub
open JobChannel.HTTPS.Agent.ServiceElf
open JobChannel.HTTPS.Agent.ServiceElf.Transport
open Harness.Spec.Images.Service (referenceByte fieldAt)

private def checked (i : Nat) : Bool :=
  if (referenceByte (0x1000 + (i+0))).toNat = 15 then
    decide (siteLength i = 0 ∨
      (1 < siteLength i ∧ (referenceByte (0x1000 + (i+1))).toNat ≠ 5))
  else true

private theorem table (i : Nat) (low : i < 0x4c6e) : checked i = true := by
  have rows : ∀ p : Fin 20, ∀ q : Fin 1024,
      p.val*1024 + q.val < 0x4c6e → checked (p.val*1024 + q.val) = true := by
    decide +kernel
  have hit := rows ⟨i/1024,by omega⟩ ⟨i%1024,by omega⟩
  change i/1024*1024 + i%1024 < 0x4c6e → checked (i/1024*1024 + i%1024) = true at hit
  rw [show i/1024*1024 + i%1024 = i by omega] at hit
  exact hit low

private theorem opcodeByte (i : Nat) (low : i < 0x4c6e) (start : siteLength i ≠ 0)
    (d : Nat) (small : d < 2) :
    atOffset (0x1000 + (i+d)) = referenceByte (0x1000 + (i+d)) := by
  have fixed : fieldAt (0x1000 + (i+d)) = none := by
    by_cases near : 0x151a ≤ i ∧ i < 0x1543
    · have region : ∀ j : Fin 41, siteLength (0x151a+j.val) = 0 ∨
          ∀ k : Fin 2, fieldAt (0x1000 + (0x151a+j.val+k.val)) = none := by
        decide +kernel
      have hit := region ⟨i-0x151a,by omega⟩
      change siteLength (0x151a+(i-0x151a)) = 0 ∨
        ∀ k : Fin 2, fieldAt (0x1000 + (0x151a+(i-0x151a)+k.val)) = none at hit
      rw [Nat.add_sub_of_le near.1] at hit
      exact (hit.resolve_left start) ⟨d,small⟩
    · unfold fieldAt
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  have bound : 0x1000 + (i+d) < count := by
    have fits : 0x1000 + 0x4c6e + 1 ≤ count := by decide
    omega
  unfold atOffset Harness.Spec.Images.Service.atOffset
  rw [ite_eq_left bound, fixed]

theorem syscallBytes (i : Nat) (low : i < 0x4c6e)
    (first : (atOffset (0x1000 + (i+0))).toNat = 15) :
    siteLength i = 0 ∨
      (1 < siteLength i ∧ (atOffset (0x1000 + (i+1))).toNat ≠ 5) := by
  by_cases zero : siteLength i = 0
  · exact Or.inl zero
  rw [opcodeByte i low zero 0 (by decide)] at first
  rw [opcodeByte i low zero 1 (by decide)]
  have hit := table i low
  rwa [checked,ite_eq_left first,decide_eq_true_eq] at hit

end Harness.Proofs.ProcessScrub
