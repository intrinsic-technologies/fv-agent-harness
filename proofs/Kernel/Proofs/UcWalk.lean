import Kernel.Proofs.UcWalkRead
import Kernel.Proofs.UcWalkSlots
import Kernel.Proofs.Translate

namespace Kernel.Proofs.Direct.UcWalk
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Walk
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 2500000

variable [inst : Bindings] {s : BusCpu} {l : Address_Translation} {p : Addr}

theorem translate (h : Walk.Machine inst s) (hs : Walk.Supervisor l)
    (access : Memory_Access_Type) (kind : access = .Memory_Read ∨ access = .Memory_Write)
    (path : Path s.external.ram s.CR3 l.linear_address p) (hp : Cache.device p) :
    (Translate l access).run s = (.ok (result l p),s) := by
  have pae : X86.CR4.PAE.run s = (.ok (1#1),s) := by
    change (Except.ok (s.CR4.extractLsb' 5 1),s) = _
    rw [h.cr4]; rfl
  have la : X86.CR4.LA57.run s = (.ok (0#1),s) := by
    change (Except.ok (s.CR4.extractLsb' 12 1),s) = _
    rw [h.cr4]; rfl
  have hm := Cache.get (inst := inst) s h.toFirmware h.env (.io hp)
  unfold Translate
  spec_bind_with pae
  spec_bind_with (show (get : Action BusCpu).run s = (.ok s,s) from rfl)
  rw [h.lme]
  spec_bind_with la
  spec_bind_with (four h.control hs access kind path)
  rw [hs.shadow]
  spec_bind_with (permission h.cr0 hs access kind p)
  spec_bind_with (no_ept s)
  spec_bind_with (specM_liftNoSourceException_run _ _ _ _ hm)
  rfl

theorem identity (h : Walk.Machine inst s) (hr : s.CR3 = 0x1a00000)
    (boot : BootPT.Ready s.external.ram) (slots : Slots s.external.ram)
    (hs : Walk.Supervisor l) (access : Memory_Access_Type)
    (kind : access = .Memory_Read ∨ access = .Memory_Write)
    (addr : Mapped l.linear_address) :
    (Translate l access).run s = (.ok (result l l.linear_address),s) := by
  refine translate h hs access kind ?_ addr.device
  rw [hr]
  exact slots.path boot addr

end Kernel.Proofs.Direct.UcWalk
