import Kernel.Proofs.ProcessSwitchNet
import Kernel.Proofs.ProcessFileRegularAnswer
import Kernel.Proofs.PrepMapSeekEntry
import Kernel.Proofs.AssemblySliceRefusedQuiet
import Kernel.Proofs.KeyHandoffFirst
import Kernel.Proofs.VisitTokenFiles

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFiles.Regular
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open NetRun.DenialVisit
open ProcessSwitch (handlerEntry byUser)
open SlotModel.SysTransition (OutsideCall)
open SlotModel.SysSeek (ReadByte onReads)
open SlotModel.NetRow
open SlotModel.NetRow.VisitTx (Answered Dispatch dispatchPlan AtFailure)
open SlotModel.NetRow.VisitTx.Clean (Plan cpuData handlerPlan through)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000

theorem serviceAccount {P : Ram → Prop}
    (keep : ∀ {i m n}, Frame (fun q => FsRun.Records q ∧ OutsideCall i q) m n → P m → P n)
    (resume : AfterAnswer P) : CallRow P (fun nr => (nr = 34 ∨ nr = 35) ∨ nr = 36) := by
  intro w e sig b j i n ip l entry call num cov next old
  by_cases svc : Transport.service KernelLinkMap.pinned (traceWith e sig b) j
  case neg =>
    obtain ⟨_,_,pos,denial⟩ := RunGuardCold.refusedQuiet entry.here entry.src entry.log call
      (.inr ⟨num,svc⟩)
    obtain ⟨m,x,_,hi,post⟩ := KeyHandoff.before_user denial.toPrefix rfl entry.here.covered
      (fun step => step.tick.kernel) next.order next.user
    have len := post.2.1
    exact resume entry (RunGuardCold.refusedReady entry.here entry.src call pos post)
      cov next (by omega) hi (keep (i := i)
        (post.2.2.1.frame.mono fun _ hp => ⟨hp.1.input,hp.2⟩) old)
  obtain rfl := serviceSlot entry.src svc
  rcases (Or.symm num) with token | num
  · obtain ⟨_,path⟩ := Token.plan entry call (BitVec.eq_of_toNat_eq token) svc
    obtain ⟨_,_,lo,hi,_,_,out⟩ :=
      byUser path (fun step => step.priv) rfl entry.here.covered next.order next.user
    obtain ⟨_,ready⟩ := out.stop
    exact resume entry ready cov next (by omega) hi (keep (i := 0) out.records old)
  have ent := LiveReplay.Checked.Kernel.Proofs.Direct.NetRun.DenialVisit.PhysicalEntry.serviceEntry entry
  have queue := LiveReplay.Checked.Kernel.Proofs.Direct.NetRun.DenialVisit.PhysicalEntry.queue entry
  rcases (Or.symm num) with rx | tx
  · have nr : regRax (traceWith e sig b j).cpu = 35 := BitVec.eq_of_toNat_eq rx
    have res : RxResident e sig b j (traceWith e sig b j) := by
      intro up
      obtain ⟨_,h,_,managed⟩ := queue.1 up
      exact ⟨h,managed.toMarked.toBetween.toResident⟩
    obtain ⟨_,_,plan⟩ := rxAnswerPlanGuard (handlerEntry entry) call svc nr
      (rxCallCutOfEntry ent call res)
    obtain ⟨k,c,lo,hi,_,_,out,_,ready⟩ :=
      byUser plan (fun s => s.1.1.priv) rfl entry.here.covered next.order next.user
    exact resume entry ready cov next (by omega) hi
      (keep (i := 0) (out.frame.mono fun _ hp => rxRecord hp.1 hp.2) old)
  have nr : regRax (traceWith e sig b j).cpu = 34 := BitVec.eq_of_toNat_eq tx
  have finish {t d} (steps : Span e sig (PhysicalTick VisitInvariant w e sig b)
      (j+1) (traceWith e sig b (j+1)) t d)
      (done : Answered w e sig b j t d) (lo : j+1+1 ≤ t) (hi : t ≤ l) :
      P (traceWith e sig b l).cpu.external := by
    obtain ⟨_,ready⟩ := done.stop ent call steps lo
    exact resume entry ready cov next (by omega) hi
      (keep (i := 0) (done.frame.mono fun _ hp => VisitTx.keepRecord hp.1 hp.2) old)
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
    byUser path (fun s => s.priv) rfl entry.here.covered next.order next.user
  · exact finish steps done (by omega) hi
  obtain ⟨i,a,d,body,cut⟩ := fail
  have good := through ent call queue.1 queue.2 hist (fun off => cut.up (d.down off))
  obtain ⟨_,_,teardown⟩ := VisitTx.Teardown.plan call cut (d.failedTables cut) good.1 good.2
  obtain ⟨v,y,kv,upper,after,atY,ret,_⟩ :=
    byUser teardown (fun s => s.priv) atC (cov.mono hi) hi next.user
  have tailP := VisitTx.Clean.reply ret (SlotModel.kernelHandler call.env) d (body.trans after)
  obtain ⟨t,f,vt,tf,tail,_,_,_,ans⟩ :=
    byUser tailP (fun s => s.priv) atY (cov.mono upper) upper next.user
  exact finish ((steps.trans after).trans tail) ans (by omega) tf

theorem serviceRows {P : Ram → Prop} (frame : ∀ {m n}, Frame ReadByte m n → P m → P n)
    (resume : AfterAnswer P) : CallRow P (fun nr => (nr = 34 ∨ nr = 35) ∨ nr = 36) := by
  refine serviceAccount ?_ resume
  intro i m n fr old
  refine frame (fr.mono ?_) old
  intro p hp
  refine ⟨?_,(onReads i hp).2⟩
  rcases hp with tab | area
  · exact tab.records
  exact ⟨by omega,by omega⟩

end Kernel.Proofs.Direct.ProcessFiles.Regular
