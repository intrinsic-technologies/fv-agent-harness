import Kernel.Proofs.UserCopyPlainReplay
import Kernel.Proofs.UserCopyPhysical
import Kernel.Proofs.VisitTxSendCleanQueue

variable [Kernel.Proofs.NetworkConfig]

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

copy_plain_replay Kernel.Proofs.CopyNetTxEnd [] in
  Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.Clean.reply

namespace Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.Clean
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Direct.NetRun.DenialVisit
open Direct.SlotModel.SysTransition (IssuedCall)
open Direct.Assembly.Slice (AnswerStop)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 550000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c : PlatformState} {i j k n : Nat} {ip : Addr}

theorem afterFailureCopy (d : Dispatch w e sig b j ip i a)
    (ent : PhysicalEntry ServiceVisits w e sig b j 0)
    (call : IssuedCall w e sig b j 0 n ip)
    (svc : Transport.service FsRun.lm (traceWith e sig b) j)
    (pre : Span e sig (PhysicalTick VisitInvariant w e sig b) (j+1)
      (traceWith e sig b (j+1)) k c)
    (path : Span e sig (PhysicalTick VisitInvariant w e sig b) i a k c)
    (tail : CopyGuard.PhysicalPlan VisitInvariant w e sig b
      (fun l y => Returned w e sig b j a l y ∧ Tx.nicOffline FsRun.lm y) k c) :
    CopyGuard.PhysicalPlan VisitInvariant w e sig b (Closed w e sig b j) k c := by
  obtain ⟨m,_,run⟩ := tail
  have finalPath : Resume.PlanCost e sig (CopyGuard.PhysicalTick VisitInvariant w e sig b) (m+14) k c
      (fun l y => Answered w e sig b j l y ∧ Tx.nicOffline FsRun.lm y) := by
    apply run.history.bind (m := 14)
    rintro l y ⟨steps,_,out,down⟩
    have old := steps.map (Q := PhysicalTick VisitInvariant w e sig b) fun _ _ _ _ _ s => s.1
    have last := Kernel.Proofs.CopyNetTxEnd.Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.Clean.reply
      out (kernelHandler call.env) d (path.trans old)
    have cut := out.cur.live.cut
    have checked := CopyGuard.offTrace last cut.actual cut.covered (fun s => s.2)
    refine (checked.map (Q := CopyGuard.PhysicalTick VisitInvariant w e sig b)
      fun _ _ _ _ _ s => ⟨s.1.1,s.2⟩).weaken fun ans => ⟨ans.2.2,ans.2.1 down⟩
  refine ⟨m+14,by omega,finalPath.history.weaken ?_⟩
  rintro l y ⟨steps,len,ans,down⟩
  have order := pre.fold (fun t _ => j+1 ≤ t) (Nat.le_refl _) (fun _ _ _ _ h _ _ => h.step)
  have old := steps.map (Q := PhysicalTick VisitInvariant w e sig b) fun _ _ _ _ _ s => s.1
  exact close (ans.close ent call svc (pre.trans old) (by omega)) fun up => (up down).elim

end Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.Clean
