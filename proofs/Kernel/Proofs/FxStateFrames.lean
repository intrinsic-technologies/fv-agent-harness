import Kernel.Proofs.FxStateSave
import Kernel.Proofs.RoleLoaderFields

namespace Kernel.Proofs.Direct.FxState
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
set_option autoImplicit false
set_option maxHeartbeats 120000

variable {i j : Fin 16} {m n : Ram} {s t : BusCpu}

theorem slot_nat (i : Fin 16) : (slot i).toNat = 0x20d210 + 912 * i.val :=
  RoleLoader.proc_nat i

theorem ValidSlot.frame (image : ValidSlot m i) (f : Frame (Save.region i) m n) :
    ValidSlot n i := by
  unfold ValidSlot
  have e : memLoad n (slot i + 24) 32 = memLoad m (slot i + 24) 32 :=
    f.load (Save.region_part i 24 4 (by decide))
  rw [e]
  exact image

theorem Saved.other (h : Saved s t i) (ne : i ≠ j) :
    Frame (Window (slot j).toNat 912) s.external.ram t.external.ram := by
  apply h.frame.mono
  intro p hp bad
  unfold Save.region Window at bad
  unfold Window at hp
  rw [slot_nat] at hp bad
  omega

end Kernel.Proofs.Direct.FxState
