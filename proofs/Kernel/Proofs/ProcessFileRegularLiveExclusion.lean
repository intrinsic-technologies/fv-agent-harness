import Kernel.Proofs.ProcessFileRegularLiveResult
import Kernel.Proofs.ProcessFileRegularCountOpen

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFiles.Regular.Holders
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open SlotModel.SysTransition (IssuedCall)
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

theorem occupiedOfLive (plan : LivePlan)
    (atIssue : ∀ {w e sig b j p n ip},
      PhysicalEntry LiveQueueVisits w e sig b j p → IssuedCall w e sig b j p n ip →
      Parents (traceWith e sig b j).cpu.external) : AtUser Occupied := by
  rcases occupiedOrUnrooted with done |
    ⟨w,e,sig,b,j,p,n,ip,l,t,ent,call,nr,_,_,_,app,_,old,
      _,_,_,_,_,_,_,u,o,d,_,_,_,_,_,_,ax,file,_,zero,_⟩
  · exact done
  exact (publishedLive plan ent call (atIssue ent call) old nr app d o u ax file zero).elim

end Kernel.Proofs.Direct.ProcessFiles.Regular.Holders
