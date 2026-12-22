import Kernel.Proofs.RoleLoaderSysArchBase
import Kernel.Proofs.UserInstrSegmentBase

namespace Kernel.Proofs.Direct.Schedule
open X86 X86.Machine X86Proofs Kernel.Spec
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

theorem basedSegments (gs : Bool) (v : Addr) : BasedSegments gs v := by
  intro s h
  cases gs with
  | false =>
    exact ⟨h.ds,h.es,withBase_valid h.fs,h.gs,⟨v,withBase_base s.FS v⟩,h.gsBase,
      h.dsRole,h.esRole,withBase_role h.fsRole,h.gsRole⟩
  | true =>
    exact ⟨h.ds,h.es,h.fs,withBase_valid h.gs,h.fsBase,⟨v,withBase_base s.GS v⟩,
      h.dsRole,h.esRole,h.fsRole,withBase_role h.gsRole⟩

end Kernel.Proofs.Direct.Schedule
