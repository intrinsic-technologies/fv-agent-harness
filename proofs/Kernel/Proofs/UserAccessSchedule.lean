import Kernel.Proofs.UserAccessBase
import Kernel.Proofs.ScheduleRunMsr

namespace Kernel.Proofs.Direct.UserAccess
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Statement
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {s : BusCpu}

theorem Ordinary.mkNull (is64 : Bool) : Ordinary (mkNullSeg is64) :=
  .null (mkNullSeg is64)

theorem OrdinaryData.afterBase (h : OrdinaryData s) (gs : Bool) (v : Addr) :
    OrdinaryData (Schedule.afterBase gs v s) := by
  cases gs
  · exact ⟨h.ds,h.es,h.fs.setBase (Schedule.set_base s.FS v),h.gs⟩
  · exact ⟨h.ds,h.es,h.fs,h.gs.setBase (Schedule.set_base s.GS v)⟩

end Kernel.Proofs.Direct.UserAccess
