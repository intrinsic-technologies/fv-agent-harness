import Kernel.Proofs.Translate
import Kernel.Proofs.SlotSupervisorWalk

namespace Kernel.Proofs.Direct.SlotSupervisor

open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Statement
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 2200000

theorem identity [inst : Bindings] {t : BusCpu} {s : Fin 16}
    (h : Walk.Machine inst t) (cr : t.CR3 = c6iMetalLayout.slotPml4 s)
    (boot : BootPT.Ready t.external.ram) (branch : Branch t.external.ram s)
    {l : Address_Translation} (hs : Walk.Supervisor l) (access : Memory_Access_Type)
    (lo : 0x100000 ≤ l.linear_address.toNat) (hi : l.linear_address.toNat < 2^30) :
    (Translate l access).run t = (.ok (Walk.wb l l.linear_address),t) := by
  have path : Path t.external.ram t.CR3 l.linear_address l.linear_address := by
    rw [cr]
    exact branch.path boot (by omega) hi
  have hp : Cache.RamAddress l.linear_address := by
    unfold Cache.RamAddress Cache.device
    omega
  have pae : X86.CR4.PAE.run t = (.ok (1#1),t) := by
    change (Except.ok (t.CR4.extractLsb' 5 1),t) = _
    rw [h.cr4]; rfl
  have la : X86.CR4.LA57.run t = (.ok (0#1),t) := by
    change (Except.ok (t.CR4.extractLsb' 12 1),t) = _
    rw [h.cr4]; rfl
  have hm := Cache.get (inst := inst) t h.toFirmware h.env (.ram hp)
  unfold Translate
  spec_bind_with pae
  spec_bind_with (show (get : Walk.Action BusCpu).run t = (.ok t,t) from rfl)
  rw [h.lme]
  spec_bind_with la
  spec_bind_with (four h.control hs access path (Walk.no_restart t _)
    (Walk.root_pcd t path.root) (Walk.root_pwt t path.root))
  rw [hs.shadow]
  spec_bind_with (Walk.rights h.cr0 h.nxe hs access l.linear_address)
  spec_bind_with (no_ept t)
  spec_bind_with (specM_liftNoSourceException_run _ _ _ _ hm)
  rfl

end Kernel.Proofs.Direct.SlotSupervisor
