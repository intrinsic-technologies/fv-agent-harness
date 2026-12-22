import Kernel.Proofs.ProcRecoveryLoadMapFrame

namespace Kernel.Proofs.Direct.ProcRecovery.Load
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open RoleLoader
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {D : Addr → Prop} {J : Addr → UInt8 → Prop}
  {i : Fin 16} {r : Role} {x y : View} {p : Addr} {v : UInt8}

theorem journal_slot (written : journal i p v) : (c6iMetalLayout.slotRange i).contains p := by
  have size := (by decide +kernel : ∀ j : Fin 16, 0x2000000 ≤ c6iMetalLayout.slotSize j) i
  unfold journal data Window at written
  change (c6iMetalLayout.slotBase i).toNat ≤ p.toNat ∧
    p.toNat < (c6iMetalLayout.slotBase i).toNat + c6iMetalLayout.slotSize i
  omega

end Kernel.Proofs.Direct.ProcRecovery.Load
