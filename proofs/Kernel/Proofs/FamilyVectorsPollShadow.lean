import Kernel.Proofs.FamilyVectorsPollThrough
import Kernel.Proofs.FamilyVectorsPollMask
import Kernel.Proofs.UserStateRegion

namespace Kernel.Proofs.Direct.SlotModel.Borrow.Poll
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {i : Fin 16} {D : Addr → Prop} {y z : View} {d : PlatformState}

theorem shadowPresent (hw : valid w) (sh : Direct.HighCert.Shadow w z y)
    (same : HighCert.Matches D y (view d)) (pres : Present d.cpu.external) : Present z.ram := by
  intro p hp
  have h1 := same.mem p (Direct.HighCert.Support.inputs D hp)
  have h2 := sh.mem p (input_unmasked hw hp)
  rw [← h2]
  change (peek y.ram p).isSome
  rw [← h1]
  exact pres p hp

theorem shadowSlot (hw : valid w) (sh : Direct.HighCert.Shadow w z y)
    (same : HighCert.Matches D y (view d)) (back : UserRun.SlotBacked d.cpu.external i) :
    UserRun.SlotBacked z.ram i := by
  intro p hp
  have hh := Direct.UserState.slot_high (s := i) hp
  have hs : Direct.HighCert.Support D p := .inr ⟨by omega,hh.2⟩
  have np : ¬ w.inPayload 3 p := fun key => (UserRun.fixed_away (i := i) hw (.inr (.inl key))).1 hp
  have h1 := same.mem p hs
  have h2 := sh.mem p np
  rw [← h2]
  change (peek y.ram p).isSome
  rw [← h1]
  exact back p hp

end Kernel.Proofs.Direct.SlotModel.Borrow.Poll
