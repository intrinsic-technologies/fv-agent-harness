import Kernel.Proofs.UserMapRunPagePost

namespace Kernel.Proofs.Direct.UserMap
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Guarantees
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000

def mapCost (m : Ram) (s : Fin 16) (va : Addr) : Nat :=
  31 + if memLoad m (pte s va) 64 = 0 then 2077 else 7

variable {s : Fin 16} {va sp ret : Addr} {x y : View}

theorem map_existing (h : MapCaller s va sp ret x) (a : PageAt s va sp x (pageBranch x.ram s va) y)
    (yes : memLoad x.ram (pte s va) 64 ≠ 0) : Cert 7 y (MapPost s va sp ret x) := by
  have top : MapReturn (bottom sp) ret x y :=
    ⟨a.pc.trans (ite_eq_right yes),a.rsp,a.regs,a.mem.symm ▸ h.words⟩
  have post : PageEffects s va sp x.ram y.ram := a.mem.symm ▸ h.existing yes
  exact (restore_map h.area h.target top).weaken fun _ r => post.finish h r

end Kernel.Proofs.Direct.UserMap
