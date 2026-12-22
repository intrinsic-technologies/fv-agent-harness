import Kernel.Proofs.ProcessFileRegularCountMode
import Kernel.Proofs.FileExecResult
import Kernel.Proofs.ProcessExecValidate
import Kernel.Proofs.ProcessFilePoolReply
import Kernel.Proofs.ProcessPathSemanticsPlan

namespace Kernel.Proofs.Direct.ProcessFiles.Regular.Holders
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)
open SlotModel.SysTransition (IssuedCall ScheduledAnswer OutsideCall)
open SlotModel.SysTransition.Driver
open SlotModel.ProcessRun.ExecPre (outsidePre ExecPreScratch outsideFromStack preCheckSpan
  commitReplyWords refusalPeerFds refusalQueueFrame guard_outside_pre)
open SlotModel.ProcessRun.Family (CommitInput ExecProgress mixedCommitInput mixedAnswerReady)
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 900000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {i : Fin 16} {j t n : Nat} {ip : Addr}

private theorem outsideValidation {m r : Ram}
    (fr : Frame (fun q => Inputs q ∧ outsidePre i q) m r) : both m → both r := by
  apply stableBoth
  apply fr.mono
  intro q hit
  have := inside hit
  refine ⟨FsRun.Records.input ⟨by omega,by omega⟩,?_,by unfold Window; omega,?_⟩
  · unfold OutsideCall Schedule.OutsideTF Window
    rw [Schedule.procTF_nat]
    rcases hit with (inode | ⟨k,row⟩ | ⟨v,cwd⟩) | ⟨v,state⟩
    · omega
    · unfold Window at row; omega
    · unfold Window at cwd; by_cases h : v.val < i.val <;> omega
    · unfold Window at state; by_cases h : v.val < i.val <;> omega
  unfold ExecPreScratch Window
  rcases hit with (inode | ⟨k,row⟩ | ⟨v,cwd⟩) | ⟨v,state⟩
  · omega
  · unfold Window at row; omega
  · unfold Window at cwd; omega
  · unfold Window at state; omega

variable [Kernel.Proofs.NetworkConfig]

private theorem validateBoth (entry : PhysicalEntry LiveQueueVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip)
    (nr : (regRax (traceWith e sig b j).cpu).toNat = 23)
    (old : both (traceWith e sig b j).cpu.external) :
    Resume.PrefixPlan e sig (Exec.CheckFor True (Exec.Body w e sig i)) (j+1)
      (traceWith e sig b (j+1)) (fun l d => Exec.ReplyAt True w e sig b j i ip l d ∨
        (Exec.CommitStop w e sig b j i ip l d ∧ both d.cpu.external)) := by
  have raw : regRax (traceWith e sig b j).cpu = 23 := BitVec.eq_of_toNat_eq nr
  by_cases cap : Assembly.Slice.ExecClosed i (traceWith e sig b) j
  · exact ((Exec.front entry call (fun h => Exec.reject h raw cap)).map
      (Q := Exec.CheckFor True (Exec.Body w e sig i))
      (fun _ _ _ _ _ hit => ⟨.inl hit.1.1,fun _ => hit.2.2,fun _ => hit.1.2.1⟩)).weaken
      fun h => .inl (Exec.deniedAtReply entry h)
  apply (Exec.checkedPlan (Exec.historyResolver ProcessPath.plan) Exec.validate
    entry call raw cap).history.bind
  rintro l d ⟨path,k,a,u,pre,dispatch,long,steps,route,slot,pool,branch⟩
  have span := (preCheckSpan b entry.here.boot.1 (Exec.dispatchMemory entry pre)
    (steps.map fun _ _ _ _ _ hit => hit.old)).1
  rcases branch with failed | ⟨sel,ready,inode,kept,auth⟩
  · have refused : Exec.RefusalAt True w e sig b j i ip l d :=
      ⟨k,a,u,pre,dispatch,long,span,route,pool,failed⟩
    exact (Exec.refusePlan call.env refused).weaken fun out => .inl out
  have fr := outsideFromStack dispatch route kept
  have accepted := mixedCommitInput entry call pre dispatch span sel fr long ⟨_,_,ready⟩ nr
  have words := accepted.replyWords (commitReplyWords dispatch route kept)
  have p := Exec.progress entry (path.map fun _ _ _ _ _ hit => hit.1)
  have advance : ExecProgress w e sig b j i l d :=
    ⟨p.physical,p.guarded,(CommitInput.frames fr).1.mono fun _ hp => .inr hp,
      refusalPeerFds fr,refusalQueueFrame fr⟩
  exact .here (.inr ⟨⟨accepted,advance,slot,inode,words,Exec.readFrame i fr,pool⟩,
    outsideValidation fr old⟩)

private theorem refuseBoth (entry : PhysicalEntry LiveQueueVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip)
    (h : Exec.ReplyAt True w e sig b j i ip t (traceWith e sig b t))
    (old : both (traceWith e sig b j).cpu.external) :
    Resume.PlanCost e sig (Framed.ExecReply.Tick w e sig) 14 t (traceWith e sig b t)
      (fun l d => j < l ∧ both d.cpu.external ∧
        RunGuardCold.AnswerReady w e sig b (Assembly.Slice.UserResources w) i
          (traceWith e sig b t).cpu.GPR[0] l d) := by
  obtain ⟨k,a,u,pre,ent,len,span,route,_,sel,z,v,mt,out,nb,_,kept⟩ := h
  have value : (traceWith e sig b t).cpu.GPR[0] = v := by
    change (view (traceWith e sig b t)).regs[0] = v
    rw [mt.regs,out.value]
  have cert := Exec.replyProof ProcessFilePool.safeReply ent route out kept nb
  apply (Framed.ExecReply.follow (k := t) (sig := sig) call.env sel cert mt).history.weaken
  rintro l d ⟨ticks,hi,selected,_,dk,x,⟨sch,words,fr⟩,same⟩
  have path := ticks.map (Q := Framed.Step w e sig) fun _ _ _ _ _ hit => hit.1
  have total := fr.trans (same.mem.mono fun _ hp => hp.1)
  have answer : ScheduledAnswer w e (traceWith e sig b) j i (traceWith e sig b t).cpu.GPR[0] d := by
    rw [value]
    exact ⟨selected,dk.ordinary (span.data.ordinary ent.data),
      ⟨same.pc.trans sch.pc,by rw [same.regs,sch.sp],by rw [same.regs,sch.tf],
        (same.mem.load SlotModel.SysTransition.retInside).trans sch.ret⟩,words.transfer same.mem,
      total.mono fun _ hp => ⟨hp.input,guard_outside_pre hp i⟩⟩
  have all := span.refusal entry.here.boot.1 path
  exact ⟨by omega,outsideValidation total old,
    mixedAnswerReady entry call pre ent all answer total (by omega)⟩

theorem execBothOf (answer : AfterAnswer both) (commit : Exec.AfterCommit both) :
    CallRow both (fun nr => nr = 23) := by
  intro w e sig b j i n ip l entry call nr cov next old
  have bound {m c} (path : Span e sig (Exec.CheckFor True (Exec.Body w e sig i))
      (j+1) (traceWith e sig b (j+1)) m c) : m ≤ l := by
    have p := Exec.progress entry (path.map fun _ _ _ _ _ hit => hit.1)
    apply Nat.le_of_not_gt
    intro gt
    have priv := ((p.physical.traced rfl call.covered).2.2 l next.order gt).priv
    exact absurd (priv.symm.trans next.user) (by decide)
  rcases validateBoth entry call nr old (l+1) (Nat.le_succ_of_le next.order) with
    ⟨m,c,path,_,out⟩ | ⟨c,path⟩
  · have hi := bound path
    have lo := path.fold (fun r _ => j < r) (by omega) (fun _ _ _ _ h _ _ => Nat.lt_succ_of_lt h)
    have eq := (path.traced rfl call.covered).2.1
    subst c
    rcases out with failed | ⟨stop,live⟩
    · obtain ⟨r,x,_,le,jr,still,ready⟩ :=
        KeyHandoff.before_user (refuseBoth entry call failed old).toPrefix rfl (cov.mono hi)
          (fun hit => hit.1.1.1.1.request.kernel.priv.1) hi next.user
      exact answer entry ready cov next jr le still
    exact commit entry call nr lo stop cov next hi live
  exact (Nat.not_succ_le_self _ (bound path)).elim

end Kernel.Proofs.Direct.ProcessFiles.Regular.Holders
