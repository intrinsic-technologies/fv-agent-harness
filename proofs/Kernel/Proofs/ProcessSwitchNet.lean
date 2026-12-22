import Kernel.Proofs.ProcessSwitchReplies
import Kernel.Proofs.AssemblyRxLive
import Kernel.Proofs.VisitTxSendRow

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessSwitch
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open NetRun.DenialVisit
open SlotModel.SysTransition (IssuedCall ScheduledAnswer OutsideS)
open SlotModel.Schedule (HeldBytes)
open SlotModel.NetRow
open Assembly.Slice (AnswerStop)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 650000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b c : PlatformState} {i : Fin 16} {j l n k : Nat} {ip : Addr}

private theorem networkCut (call : IssuedCall w e sig b j 0 n ip)
    (stop : AnswerStop w e sig b j 0 k c)
    (answer : ∃ r, ScheduledAnswer w e (traceWith e sig b) j 0 r c)
    (keep : ∀ v, v ≠ 0 → Frame (HeldBytes v) (traceWith e sig b j).cpu.external c.cpu.external)
    (lo : j < k) (hi : k ≤ l) : CallCut w e sig b j 0 ip l := by
  obtain ⟨r,ans⟩ := answer
  obtain ⟨v,ready⟩ := stop
  obtain ⟨_,stored⟩ := ready.words
  have eq : v = r := stored.result.read.symm.trans ans.answer.words.result.read
  subst v
  exact scheduledCut call ready ans keep lo hi

theorem rxCut (entry : PhysicalEntry LiveQueueVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip) (nr : regRax (traceWith e sig b j).cpu = 35)
    (svc : Transport.service KernelLinkMap.pinned (traceWith e sig b) j)
    (lt : j < l) (user : (traceWith e sig b l).cpu.CPL = 3) :
    CallCut w e sig b j i ip l := by
  obtain rfl := serviceSlot entry.src svc
  have ent := LiveReplay.Checked.Kernel.Proofs.Direct.NetRun.DenialVisit.PhysicalEntry.serviceEntry entry
  have queue := LiveReplay.Checked.Kernel.Proofs.Direct.NetRun.DenialVisit.PhysicalEntry.queue entry
  have res : RxResident e sig b j (traceWith e sig b j) := by
    intro up
    obtain ⟨_,h,_,managed⟩ := queue.1 up
    exact ⟨h,managed.toMarked.toBetween.toResident⟩
  obtain ⟨_,_,plan⟩ := rxAnswerPlanGuard (handlerEntry entry) call svc nr
    (rxCallCutOfEntry ent call res)
  obtain ⟨k,c,lo,hi,_,_,out,stop⟩ :=
    byUser plan (fun s => s.1.1.priv) rfl entry.here.covered lt user
  exact networkCut call stop out.answer (fun _ ne => OutsideS.held rxApart out.frame ne)
    (by omega) hi

open SlotModel.NetRow.VisitTx (Answered Dispatch dispatchPlan AtFailure)
open SlotModel.NetRow.VisitTx.Clean (Plan cpuData handlerPlan through reply)

private theorem txAnswerCut (ent : PhysicalEntry ServiceVisits w e sig b j 0)
    (call : IssuedCall w e sig b j 0 n ip)
    (steps : Span e sig (PhysicalTick VisitInvariant w e sig b) (j+1)
      (traceWith e sig b (j+1)) k c)
    (done : Answered w e sig b j k c) (lo : j+1+1 ≤ k) (hi : k ≤ l) :
    CallCut w e sig b j 0 ip l := by
  exact networkCut call (done.stop ent call steps lo) done.answer
    (fun _ ne => OutsideS.held VisitTx.apart done.frame ne) (by omega) hi

theorem txCut (entry : PhysicalEntry LiveQueueVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip) (nr : regRax (traceWith e sig b j).cpu = 34)
    (svc : Transport.service KernelLinkMap.pinned (traceWith e sig b) j)
    (lt : j < l) (user : (traceWith e sig b l).cpu.CPL = 3) :
    CallCut w e sig b j i ip l := by
  obtain rfl := serviceSlot entry.src svc
  have ent := LiveReplay.Checked.Kernel.Proofs.Direct.NetRun.DenialVisit.PhysicalEntry.serviceEntry entry
  have queue := LiveReplay.Checked.Kernel.Proofs.Direct.NetRun.DenialVisit.PhysicalEntry.queue entry
  have head : Plan w e sig b (fun i a =>
      Dispatch w e sig b j ip i a ∧ AtCut VisitInvariant w e sig b j i a)
      (j+1) (traceWith e sig b (j+1)) := by
    obtain ⟨m,pos,path⟩ := dispatchPlan (handlerEntry entry) call svc nr
    refine ⟨m,pos,path.weaken ?_⟩
    intro i a out
    have cpu := rxPrefixGuarded b ent.here.boot.1 out.1.path
    exact ⟨cpu.map (fun _ _ _ _ _ s => cpuData s),out⟩
  have joined : Plan w e sig b (fun k c =>
      Answered w e sig b j k c ∨ AtFailure w e sig b j ip k c)
      (j+1) (traceWith e sig b (j+1)) :=
    head.after fun out => handlerPlan out.1 ent call nr out.2 queue.1
  obtain ⟨_,pos,path⟩ := joined
  obtain ⟨k,c,lo,hi,steps,atC,hist,done | fail⟩ :=
    byUser path (fun s => s.priv) rfl entry.here.covered lt user
  · exact txAnswerCut ent call steps done (by omega) hi
  obtain ⟨i,a,d,body,cut⟩ := fail
  have good := through ent call queue.1 queue.2 hist (fun off => cut.up (d.down off))
  obtain ⟨_,_,teardown⟩ := VisitTx.Teardown.plan call cut (d.failedTables cut) good.1 good.2
  have cov := (steps.traced (b₀ := b) rfl entry.here.covered).1
  obtain ⟨v,y,kv,upper,after,atY,ret,_⟩ :=
    byUser teardown (fun s => s.priv) atC cov hi user
  have tailP := reply ret (SlotModel.kernelHandler call.env) d (body.trans after)
  obtain ⟨t,f,vt,tf,tail,_,_,_,ans⟩ :=
    byUser tailP (fun s => s.priv) atY (after.traced atC cov).1 upper user
  exact txAnswerCut ent call ((steps.trans after).trans tail) ans (by omega) tf

end Kernel.Proofs.Direct.ProcessSwitch
