import Kernel.Proofs.UserAccessBase
import Kernel.Proofs.RunNmiReturn
import Kernel.Proofs.SysTransitionReturn

namespace Kernel.Proofs.Direct.UserAccess
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open RunNmi
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {seg : Segment} {s : BusCpu}

theorem Ordinary.filtered (h : Ordinary seg) (valid : RunNmi.ValidData seg) :
    Ordinary (RunNmi.filtered seg) := by
  rcases valid.result.2 with ⟨e,_⟩ | e
  · rw [e]; exact h
  · rw [e]; exact .null seg

theorem Ordinary.restored (seg : Segment) (a : Addr) : Ordinary (RunNmi.restored seg a) :=
  (Ordinary.null seg).setBase (putBase seg a)

theorem Ordinary.invalidateBase (h : Ordinary seg) (valid : RunNmi.ValidData seg) :
    Ordinary (RunNmi.based seg) := by
  unfold RunNmi.based
  split
  · exact .restored _ _
  · exact h.filtered valid

theorem OrdinaryData.invalidate (h : OrdinaryData s) (valid : RunNmi.Segments s) :
    OrdinaryData (RunNmi.invalidate s) :=
  ⟨h.ds.filtered valid.ds,h.es.filtered valid.es,h.fs.invalidateBase valid.fs,
    h.gs.invalidateBase valid.gs⟩

theorem OrdinaryData.leaveUser (h : OrdinaryData s) (valid : RunNmi.Segments s)
    (b : X86.State Ram) : OrdinaryData (RunNmi.leaveUser b s) :=
  OrdinaryData.invalidate (h.transfer rfl rfl rfl rfl)
    ⟨valid.ds,valid.es,valid.fs,valid.gs,valid.fsBase,valid.gsBase⟩

theorem Ordinary.uss : Ordinary RunNmi.uss := ⟨rfl,rfl⟩

end Kernel.Proofs.Direct.UserAccess
