import Kernel.Proofs.SlotUcBranch
import Kernel.Proofs.SlotUcWalk
import Kernel.Proofs.SlotUcLogical

namespace Kernel.Proofs.Direct.SlotUc

open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

variable [inst : Bindings] {t : BusCpu} {s : Fin 16} {l : Address_Translation} {p : Addr}

theorem translate (h : Walk.Machine inst t) (hs : Walk.Supervisor l)
    (access : Memory_Access_Type) (kind : access = .Memory_Read ∨ access = .Memory_Write)
    (path : Path t.external.ram t.CR3 l.linear_address p) (hp : Cache.device p) :
    (Translate l access).run t = (.ok (UcWalk.result l p),t) := by
  have pae : X86.CR4.PAE.run t = (.ok (1#1),t) := by
    change (Except.ok (t.CR4.extractLsb' 5 1),t) = _
    rw [h.cr4]; rfl
  have la : X86.CR4.LA57.run t = (.ok (0#1),t) := by
    change (Except.ok (t.CR4.extractLsb' 12 1),t) = _
    rw [h.cr4]; rfl
  have hm := Cache.get (inst := inst) t h.toFirmware h.env (.io hp)
  unfold Translate
  spec_bind_with pae
  spec_bind_with (show (get : Walk.Action BusCpu).run t = (.ok t,t) from rfl)
  rw [h.lme]
  spec_bind_with la
  spec_bind_with (four h.control hs access kind path)
  rw [hs.shadow]
  spec_bind_with (UcWalk.permission h.cr0 hs access kind p)
  spec_bind_with (no_ept t)
  spec_bind_with (specM_liftNoSourceException_run _ _ _ _ hm)
  rfl

theorem identity (h : Walk.Machine inst t) (hr : t.CR3 = c6iMetalLayout.slotPml4 s)
    (branch : Branch t.external.ram s) (slots : UcWalk.Slots t.external.ram)
    (hs : Walk.Supervisor l) (access : Memory_Access_Type)
    (kind : access = .Memory_Read ∨ access = .Memory_Write)
    (addr : UcWalk.Mapped l.linear_address) :
    (Translate l access).run t = (.ok (UcWalk.result l l.linear_address),t) := by
  refine translate h hs access kind ?_ addr.device
  rw [hr]
  exact branch.path slots addr

theorem Branch.mapping {m : Ram} (branch : Branch m s) (slots : UcWalk.Slots m) :
    Mapping inst m (c6iMetalLayout.slotPml4 s) := by
  refine fun {t} h hr memory {l} hs access kind addr => ?_
  subst m
  exact identity h hr branch slots hs access kind addr

theorem Mapping.boot {m : Ram} (boot : BootPT.Ready m) (slots : UcWalk.Slots m) :
    Mapping inst m 0x1a00000 := by
  refine fun {t} h hr memory {l} hs access kind addr => ?_
  subst m
  refine translate h hs access kind ?_ addr.device
  rw [hr]
  exact Path.of_boot (slots.path boot addr)

variable {a off : Addr} {n : Nat} {seg : Segment}

end Kernel.Proofs.Direct.SlotUc
