import Kernel.Proofs.VisitTxSendCleanJoin
import Kernel.Proofs.NicBarNetTxHead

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

theorem afterFailure (d : Dispatch w e sig b j ip i a)
    (ent : PhysicalEntry ServiceVisits w e sig b j 0)
    (call : IssuedCall w e sig b j 0 n ip)
    (svc : Transport.service FsRun.lm (traceWith e sig b) j)
    (pre : Span e sig (PhysicalTick VisitInvariant w e sig b) (j+1)
      (traceWith e sig b (j+1)) k c)
    (path : Span e sig (PhysicalTick VisitInvariant w e sig b) i a k c)
    (tail : PhysicalPlan VisitInvariant w e sig b
      (fun l y => Returned w e sig b j a l y ∧ Tx.nicOffline FsRun.lm y) k c) :
    PhysicalPlan VisitInvariant w e sig b (Closed w e sig b j) k c := by
  obtain ⟨m,_,run⟩ := tail
  have finalPath : Resume.PlanCost e sig (PhysicalTick VisitInvariant w e sig b) (m+14) k c
      (fun l y => Answered w e sig b j l y ∧ Tx.nicOffline FsRun.lm y) := by
    apply run.history.bind (m := 14)
    rintro l y ⟨steps,_,out,down⟩
    exact (reply out (kernelHandler call.env) d (path.trans steps)).weaken
      fun ans => ⟨ans.2.2,ans.2.1 down⟩
  refine ⟨m+14,by omega,finalPath.history.weaken ?_⟩
  rintro l y ⟨steps,len,ans,down⟩
  have order := pre.fold (fun t _ => j+1 ≤ t) (Nat.le_refl _) (fun _ _ _ _ h _ _ => h.step)
  exact close (ans.close ent call svc (pre.trans steps) (by omega)) fun up => (up down).elim

theorem queueOf (teardown : ∀ {w e sig b j k a c n ip}, IssuedCall w e sig b j 0 n ip →
    FailedCut w e sig b j a k c → NicBar.Tables c.cpu.external c.cpu.CR3 →
    c.nic.dev.adminHead = 11 → c.nic.dev.ctrl.failed = false →
    PhysicalPlan VisitInvariant w e sig b
      (fun l y => Returned w e sig b j a l y ∧ Tx.nicOffline FsRun.lm y) k c)
    {i : Fin 16} (ent : PhysicalEntry ServiceVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip)
    (accepts : (regRax (traceWith e sig b j).cpu).toNat = 34 ∧
      Transport.service KernelLinkMap.pinned (traceWith e sig b) j)
    (queue : LiveQueue e sig b j (traceWith e sig b j)) :
    PhysicalPlan VisitInvariant w e sig b (fun k c =>
      AnswerStop w e sig b j i k c ∧ Transfer (traceWith e sig b) j k ∧
      RunGuardCold.ParkLocal (traceWith e sig b) k c ∧ LiveQueue e sig b k c)
      (j+1) (traceWith e sig b (j+1)) := by
  obtain ⟨num,svc⟩ := accepts
  have nr : regRax (traceWith e sig b j).cpu = 34 := BitVec.eq_of_toNat_eq (by simpa using num)
  obtain rfl := serviceSlot ent.src svc
  obtain ⟨m,pos,run⟩ := untilStop ent call svc nr queue
  obtain ⟨len,plan⟩ := RunGuardCold.Cost.bindVariable run.history
    (S := Closed w e sig b j) (by
      rintro k c ⟨pre,_,(stop|⟨⟨i,a,d,steps,cut⟩,head,ok⟩)⟩
      · exact ⟨0,.here stop⟩
      obtain ⟨p,_,path⟩ := afterFailure d ent call svc pre steps
        (teardown call cut (d.failedTables cut) head ok)
      exact ⟨p,path⟩)
  exact ⟨m+len,by omega,plan⟩

end Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.Clean
