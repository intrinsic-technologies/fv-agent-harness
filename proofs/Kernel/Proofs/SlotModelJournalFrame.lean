import Kernel.Proofs.Effects
import Kernel.Proofs.MacLogJournal

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86.Machine Kernel.Spec Kernel.Spec.Platform
set_option autoImplicit false

variable {z : Write}

theorem journalFrame (m : Ram) {P : Addr → Prop}
    (safe : ∀ p v, (p,v) ∈ z.journal → ¬ P p) : Frame P m (z.ram m) := by
  have eq : z.ram m = MacLog.replay m z.journal := by
    cases z with
    | none => rfl
    | store a v => exact MacLog.Journal.store m a v
  intro p hp
  rw [eq,MacLog.read_replay,MacLog.select.empty.mpr (fun v mem => safe p v mem hp)]
  rfl

end Kernel.Proofs.Direct.SlotModel.SysTransition
