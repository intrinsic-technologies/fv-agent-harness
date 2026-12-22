import Kernel.Spec.Guarantees.Configured
import Kernel.Spec.CoveredRun.Roles

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

namespace Kernel.Proofs.CoveredRun
open Kernel.Spec Kernel.Spec.CoveredRun Kernel.Spec.Platform
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions

private theorem endpointOwner {i : Fin 16} {fd : Fin 32} {p kind : Nat}
    (tag : kind = 3 ∨ kind = 4)
    (ep : Transport.endpoint i.val fd.val = 2 * p + (kind - 3) + 1) :
    OwnsBootPipeEnd i p kind := by
  unfold Transport.endpoint at ep
  unfold OwnsBootPipeEnd
  split at ep <;> omega

theorem roleRights {d : Destination} (conf : ConfinementGuarantee (configured d) d)
    {r : Run (configured d)} {t : Nat} (cov : r.Covered t) : RoleRights r t := by
  intro user
  have transport := conf.transport r.signals
  have step := (transport.2 _ _ _ r.boot).2.2 t cov
  obtain ⟨running, _, pipes, roles⟩ := step.2.2.2.2.2.1 user
  refine ⟨running, ?_⟩
  intro i live
  obtain ⟨original, network⟩ := roles i live
  refine ⟨original, ?_, ?_, ?_⟩
  · intro other
    exact Classical.byContradiction fun nz => other (network nz).1
  · intro slot
    have small : i.val < 3 := by rcases slot with rfl | rfl <;> decide
    have ne : i.val ≠ 1 := by rcases slot with rfl | rfl <;> decide
    obtain ⟨_, _, le, _, history⟩ := original small
    obtain ⟨_, _, _, _, fs, fork⟩ := history t le (Nat.le_refl t)
    rw [ite_eq_right ne] at fs fork
    exact ⟨fs, fork⟩
  · intro fd
    have entry := pipes.2 i fd live
    dsimp only at entry ⊢
    constructor
    · by_cases free : (ramReadU16 (r.state t).cpu.external
          (Transport.fdAddr KernelLinkMap.pinned i fd)).toNat = 0
      · exact Nat.le_trans (Nat.le_of_eq free) (Nat.zero_le _)
      exact (entry free).1
    · intro nz tag boot
      obtain ⟨_, _, flag, number, j, ep⟩ := (entry nz).2.2 tag boot
      exact ⟨endpointOwner (fd := j) tag (ep.trans number), flag⟩

end Kernel.Proofs.CoveredRun
