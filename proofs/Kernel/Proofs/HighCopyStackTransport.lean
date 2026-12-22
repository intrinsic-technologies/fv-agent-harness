import Kernel.Proofs.HighCopyStackLeaf
import Kernel.Proofs.HighCopyStackTrace
import Kernel.Proofs.HighCertPauses
import Kernel.Proofs.RunServiceSlot

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.StackOnly
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Checked.Ena Kernel.Spec.Elf
open Direct.HighCopy (RxLog TxLog rxAt)
open Kernel.Proofs.Direct.ProcessRun (lm)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {art : KernelArtifact}
variable {j k t n head : Nat} {b base c : PlatformState} {pkt : RxCompletion}
variable {live : List RxCompletion} {Q : View → Prop} {D : Addr → Prop}
variable {m : Ram} {slot : Fin 16} {va buf s ret len : Addr} {wr : Bool} {x y : View}

namespace HighCert

theorem Trace.rx_ioStores {o : StepObs}
    (step : Trace D (RxLog m slot va buf n) w e sig t (traceWith e sig b t) c o) :
    Transport.ioStores lm art (traceWith e sig b) t (storesAt e (steppedWith e sig b t)) :=
  Direct.HighCopy.rx_ioStores step.rx.2

end HighCert

namespace UserCopy.Bulk
open Kernel.Proofs.Direct.UserCopy.Bulk (Post)
open Kernel.Proofs.Direct.SlotModel.StackOnly.HighCert (Track)

omit [Kernel.Proofs.NetworkConfig] in
theorem Request.ofSlot (h : SlotModel.UserCopy.Bulk.Request m wr slot va len s ret x) :
    Request m wr slot va len s ret x := by
  have := h.hi
  have := h.lo
  have stk : Inside Workspace s 80 :=
    ⟨h.stack.1,h.stack.2.1,fun p lo hi => by unfold Workspace; omega⟩
  exact ⟨⟨h.pc,h.sp,stk,h.fetch,h.target⟩,h.procArg,h.start,h.size,h.data,h.frame,h.lo,h.hi⟩

end UserCopy.Bulk

end Kernel.Proofs.Direct.SlotModel.StackOnly
