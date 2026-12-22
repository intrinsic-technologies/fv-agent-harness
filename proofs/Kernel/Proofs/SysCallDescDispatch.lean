import Kernel.Proofs.SysCallFcntlStages
import Kernel.Proofs.SysCallDup2Run

namespace Kernel.Proofs.Direct.SlotModel.SysTransition.History
slot_history Safe.routePipe2
slot_history Safe.tail20833a
slot_history Safe.routeDup2
slot_history Safe.tail208458
end Kernel.Proofs.Direct.SlotModel.SysTransition.History

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Desc
open X86 X86.Machine X86Proofs X86Proofs.Refine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Proofs.Direct.LoaderBoundary (AvoidCert Avoids)
open Kernel.Proofs.Direct.SlotModel.SysTransition (Fresh Origin)
open Kernel.Proofs.Direct.SlotModel.FsRun.Fcntl.Quiet (HP liftH)
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 8192

variable {i : Fin 16} {u x y : View} {ret : Addr}

theorem dup2Caller {p : Fin 16} (call : SysTransition.Caller p ret x)
    (stack : Fcntl.Stack x.regs[4]) (h : SysTransition.Handler x 28 ret y) : Fcntl.Caller y p ret :=
  ⟨(h.keep 7 (by decide) (by decide)).trans call.proc,
    by rw [h.keep 4 (by decide) (by decide)]; exact stack,call.low,h.word⟩

end Kernel.Proofs.Direct.SlotModel.FsRun.Desc
