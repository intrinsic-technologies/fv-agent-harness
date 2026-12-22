import Kernel.Proofs.UserRunPublic

namespace Kernel.Proofs.Direct.ProcRecovery.Load
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Guarantees
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

theorem slot_public {i : Fin 16} {p : Addr} (ne : i ≠ 0)
    (hp : (c6iMetalLayout.slotRange i).contains p) : ¬ Kernel.Spec.PageTable.privatePage.contains p := by
  intro hq
  have h0 := UserRun.private_slot hq
  have d := c6iMetalLayout_valid.slotsPairwiseDisjoint i 0 ne
  unfold PhysRange.disjoint at d
  have := hp.1
  have := hp.2
  have := h0.1
  have := h0.2
  omega

variable {i : Fin 16} {s src info page stop size done len va filesz : Addr} {x y z : View}
  {m t : Ram} {w : InitialWorld} {D : Addr → Prop} {j : Nat}

end Kernel.Proofs.Direct.ProcRecovery.Load
