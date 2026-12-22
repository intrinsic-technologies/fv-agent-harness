import Kernel.Proofs.UserMapRunSlotPage

namespace Kernel.Proofs.Direct.UserMap
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open HighCert (Track)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {s : Fin 16} {va sp ret : Addr} {x y : View}
variable {D : Addr → Prop} {J : Addr → UInt8 → Prop}

theorem after_zero (h : MapCaller s va sp ret x) (z : PageZero s va sp x y)
    (hole : memLoad x.ram (pte s va) 64 = 0) : Cert 10 y (MapPost s va sp ret x) := by
  refine (install_page h z).bind (m := 7) fun u ins => ?_
  have top : MapReturn (bottom sp) ret x u :=
    ⟨ins.pc,ins.rsp,ins.regs,ins.mem.symm ▸ z.saved h⟩
  have post : PageEffects s va sp x.ram u.ram := ins.mem.symm ▸ z.effects h hole
  exact (restore_map h.area h.target top).weaken fun _ r => post.finish h r

end Kernel.Proofs.Direct.UserMap

namespace Kernel.Proofs.Direct.SlotModel
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

slot_rule UserMap.after_zero

end Kernel.Proofs.Direct.SlotModel
