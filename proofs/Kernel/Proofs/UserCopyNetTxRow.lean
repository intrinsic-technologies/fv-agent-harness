import Kernel.Proofs.UserCopyNetTxJoin
import Kernel.Proofs.UserCopyNetTxEnd
import Kernel.Proofs.UserCopyPhysicalLive
import Kernel.Proofs.UserCopyTeardownPlan

variable [Kernel.Proofs.NetworkConfig]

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

theorem queueOfCopy (teardown : ∀ {w e sig b j k a c n ip}, IssuedCall w e sig b j 0 n ip →
    FailedCut w e sig b j a k c → NicBar.Tables c.cpu.external c.cpu.CR3 →
    c.nic.dev.adminHead = 11 → c.nic.dev.ctrl.failed = false →
    CopyGuard.PhysicalPlan VisitInvariant w e sig b
      (fun l y => Returned w e sig b j a l y ∧ Tx.nicOffline FsRun.lm y) k c)
    {i : Fin 16} (ent : PhysicalEntry ServiceVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip)
    (accepts : (regRax (traceWith e sig b j).cpu).toNat = 34 ∧
      Transport.service KernelLinkMap.pinned (traceWith e sig b) j)
    (queue : LiveQueue e sig b j (traceWith e sig b j)) :
    CopyGuard.PhysicalPlan VisitInvariant w e sig b (fun k c =>
      AnswerStop w e sig b j i k c ∧ Transfer (traceWith e sig b) j k ∧
      RunGuardCold.ParkLocal (traceWith e sig b) k c ∧ LiveQueue e sig b k c)
      (j+1) (traceWith e sig b (j+1)) := by
  obtain ⟨num,svc⟩ := accepts
  have nr : regRax (traceWith e sig b j).cpu = 34 := BitVec.eq_of_toNat_eq (by simpa using num)
  obtain rfl := serviceSlot ent.src svc
  obtain ⟨m,pos,run⟩ := untilStopCopy ent call svc nr queue
  obtain ⟨len,plan⟩ := RunGuardCold.Cost.bindVariable run.history
    (S := Closed w e sig b j) (by
      rintro k c ⟨pre,_,(stop|⟨⟨i,a,d,steps,cut⟩,head,ok⟩)⟩
      · exact ⟨0,.here stop⟩
      have old := pre.map (Q := PhysicalTick VisitInvariant w e sig b) fun _ _ _ _ _ s => s.1
      obtain ⟨p,_,path⟩ := afterFailureCopy d ent call svc old steps
        (teardown call cut (d.failedTables cut) head ok)
      exact ⟨p,path⟩)
  exact ⟨m+len,by omega,plan⟩

end Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.Clean

namespace Kernel.Proofs.Direct.CopyGuard
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Direct.Assembly.Slice (AnswerStop)
open SlotModel.NetRow.VisitTx
set_option autoImplicit false
set_option maxRecDepth 8192

theorem txLive : LiveQueueRow
    (fun r _ s k => r = 34 ∧ Transport.service KernelLinkMap.pinned s k) AnswerStop := by
  intro w e sig b k i n ip ent call accepts live
  exact Clean.queueOfCopy teardownPlan ent call accepts live

end Kernel.Proofs.Direct.CopyGuard
