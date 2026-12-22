import Kernel.Proofs.SlotModelLive
import Kernel.Proofs.SysTransitionEntry
import Kernel.Proofs.UserStateAccess
import Kernel.Proofs.UserRunWrapper

namespace Kernel.Proofs.Direct.SlotModel
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {w : InitialWorld} {e : PlatformEnv} {b c : PlatformState} {i : Fin 16}
variable {s a d t : BusCpu}

theorem entryCore [inst : Bindings] (h : UserState.Hardware inst i s)
    (ds : s.DS.is_code.isSome ∧ s.DS.is_64bit_mode_data_segment.isSome)
    (ip : Addr) : Schedule.SlotCore inst (SysTransition.enter s ip) := by
  have m := h.machine
  refine ⟨⟨⟨m.cr0,m.pat,m.deft,m.fixed,m.base,m.mask⟩,m.env,m.cr4,m.nxe,m.lme,m.lma,m.cr3⟩,
    SysTransition.entryCS_flat,rfl,rfl,(by change Segment_Selector.RPL (8#16) = 0; rfl),rfl,
    h.debug,?_,
    ⟨h.focus.boot,.inr ⟨i,h.root,h.focus.supervisor⟩⟩,rfl⟩
  intro stack
  cases stack
  · exact ds
  · exact ⟨rfl,rfl⟩

end Kernel.Proofs.Direct.SlotModel
