import Kernel.Proofs.RegistryNic
import Kernel.Proofs.NicBarReplay
import Kernel.Proofs.UserMapRunReset

namespace Kernel.Proofs.Registry

open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Execution
open Kernel.Spec.World (InitialWorld)
open Direct
set_option autoImplicit false

variable {w : InitialWorld} {e : PlatformEnv} {b : PlatformState} {t : BusCpu}
  {x y : View} {m n : Ram} {count off : Nat} {next bp p : Addr} {src : NicBar.Source}
  {s : Fin 16}

def contextBytes (s : Fin 16) (p : Addr) : Prop :=
  Window (RoleLoader.proc s).toNat 688 p ∨ Window ((RoleLoader.proc s).toNat + 716) 60 p

theorem outside_context (s : Fin 16) (hp : loadingBytes p) : ¬ contextBytes s p := by
  unfold contextBytes Window
  rw [RoleLoader.proc_nat]
  rcases hp with ⟨i,role⟩ | (⟨i,fd⟩ | file) | pid
  · unfold Window at role
    by_cases lt : i.val < s.val <;> omega
  · unfold Window at fd
    by_cases lt : i.val < s.val <;> omega
  · omega
  · unfold Window at pid
    omega

theorem loading_outside_reset (s : Fin 16) (lo : 0x1220000 ≤ bp.toNat)
    (hp : loadingBytes p) : UserMap.outsideReset s bp p := by
  have bounds := loading_bounds hp
  have leaf := (SlotInit.bounds s 3 (by decide)).1
  have region := outside_context s hp
  unfold contextBytes Window at region
  rw [RoleLoader.proc_nat] at region
  unfold UserMap.outsideReset UserMap.leaves Window
  rw [UserMap.count_nat]
  omega

end Kernel.Proofs.Registry
