import Kernel.Proofs.SlotTrackReadQuantified
import Kernel.Proofs.RandomRunBuffers
import Kernel.Proofs.UserCopyRunSlotSuccess
import Kernel.Proofs.HighCertKernelPlan
import Kernel.Proofs.SlotModelHandlers
import Kernel.Proofs.SysTransitionSchedule
import Kernel.Proofs.RandomRunUAccess
import Kernel.Proofs.RandomRunSlotUAccess

namespace Kernel.Proofs.Direct.SlotModel.StackCopy
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Proofs.Direct.RandomRun (Caller capped)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

variable {x : View}

theorem Local.Kernel.Proofs.Direct.SlotModel.RandomRun.saveCaller (h : Caller x) :
    SCert 7 x (Direct.UserCopy.Pushed 0x206bc0 0x123fee8 x) :=
  UserCopy.saveAtK Direct.RandomRun.syscallSave (by decide) h.pc h.sp
    SlotModel.RandomRun.syscallStack (by decide) (by decide)

theorem Local.Kernel.Proofs.Direct.SlotModel.RandomRun.saveBlock (pc : x.pc = 0x2068c0)
    (sp : x.regs[4] = 0x123fe98) : SCert 7 x (Direct.UserCopy.Pushed 0x2068c0 0x123fe68 x) :=
  UserCopy.saveAtK Direct.RandomRun.blockSave (by decide) pc sp
    SlotModel.RandomRun.blockStack (by decide) (by decide)

stack_read RandomRun.start
stack_read RandomRun.checked
stack_read RandomRun.denied

track_read_quantified RandomRun.toCopy

track_read_quantified RandomRun.fromCopy
track_read_quantified RandomRun.accessGranted
track_read_quantified RandomRun.accessDenied
end Kernel.Proofs.Direct.SlotModel.StackCopy
