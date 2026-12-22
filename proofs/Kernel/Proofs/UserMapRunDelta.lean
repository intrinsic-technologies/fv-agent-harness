import Kernel.Proofs.UserMapRunTranslate

namespace Kernel.Proofs.Direct.UserMap
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.PageTable SlotMap
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {s t : Fin 16} {m n : Ram} {va v sp bp ret : Addr} {x y : View}

theorem reset_translation (h : SlotInit.Installed s m) (v : Addr) :
    translatePA m s v = 0 := by
  have empty (p : Nat) (lo : 3 ≤ p) (hi : p < 67) (l : Fin 512) :
      memLoad m (cell s p l) 64 = 0 := by
    rw [(h p hi l).read]
    simp [initialWord,nextPage,show p ≠ 0 by omega,show p ≠ 1 by omega,show p ≠ 2 by omega]
  unfold translatePA
  split
  · rename_i small
    have := small.dir_lt
    rw [pte,empty _ (by omega) (by omega),ite_eq_left rfl]
  split
  · rename_i big
    have := big.dir_lt
    rw [pde,empty _ (by omega) (by omega),ite_eq_left rfl]
  rfl

end Kernel.Proofs.Direct.UserMap
