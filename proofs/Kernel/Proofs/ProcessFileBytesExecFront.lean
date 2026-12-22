import Kernel.Proofs.FileExecPool
import Kernel.Proofs.ProcessFileBytesPaths
import Kernel.Proofs.FamilyExecCommitInput

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFiles.Exec
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.ProcessRun
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)
open SlotModel.ProcessRun (ExecRoute)
open SlotModel.ProcessRun.ExecPre (AnswerModel PreKept ReplyKeep returnKept savedKept
  outsideFromStack guard_outside_pre outsidePre)
open SlotModel.ProcessRun.Family (mixedAnswerReady)
open SlotModel.SysTransition.Driver
open SlotModel.SysTransition (IssuedCall)
open Direct.LoaderBoundary (AvoidCert)
open Kernel.Proofs.Direct.Schedule (procTF procTF_nat cell)
open Kernel.Proofs.Direct.SlotModel.SysTransition (AtDispatchEntry AtSchedule ScheduledAnswer
  GuardBytes stateCell state_field rax_nat answer_write Reply)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c : PlatformState} {i : Fin 16} {j k l t n : Nat} {claim : Prop} {ip v : Addr} {u z : View}

theorem stopPlan (safe : ProcessFilePool.SafeReply)
    (entry : PhysicalEntry LiveQueueVisits w e sig b j i) (call : IssuedCall w e sig b j i n ip)
    (h : ReplyAt claim w e sig b j i ip t c) :
    Resume.PlanCost e sig (Framed.ExecReply.Tick w e sig) 14 t c (ProcessFileBytes.Stopped w e sig b j i) := by
  obtain ⟨k,a,u,pre,ent,len,span,route,pool,sel,z,v,mt,out,nb,_,kept⟩ := h
  have value : c.cpu.GPR[0] = v := by
    change (view c).regs[0] = v
    rw [mt.regs,out.value]
  have cert := replyProof safe ent route out kept nb
  apply (Framed.ExecReply.follow (k := t) (sig := sig) call.env sel cert mt).history.weaken
  rintro l d ⟨ticks,hi,selected,_,dk,x,⟨sch,words,fr⟩,same⟩
  have path := ticks.map (Q := Framed.Step w e sig) fun _ _ _ _ _ hit => hit.1
  have total := fr.trans (same.mem.mono fun _ hp => hp.1)
  have answer : ScheduledAnswer w e (traceWith e sig b) j i c.cpu.GPR[0] d := by
    rw [value]
    exact ⟨selected,dk.ordinary (span.data.ordinary ent.data),
      ⟨same.pc.trans sch.pc,by rw [same.regs,sch.sp],by rw [same.regs,sch.tf],
        (same.mem.load SlotModel.SysTransition.retInside).trans sch.ret⟩,words.transfer same.mem,
      total.mono fun _ hp => ⟨hp.input,guard_outside_pre hp i⟩⟩
  have all := span.refusal entry.here.boot.1 path
  have peers := (SlotModel.ProcessRun.Family.CommitInput.frames total).2
  exact ⟨⟨_,mixedAnswerReady entry call pre ent all answer total (by omega)⟩,
    fun v ne => (peers v ne).mono fun _ hp => ProcessSwitch.IssueBytes.survivor hp⟩

theorem frontWithPeers (resolve : Resolver False) (validate : Validate)
    (safe : ProcessFilePool.SafeReply)
    (entry : PhysicalEntry LiveQueueVisits w e sig b j i) (call : IssuedCall w e sig b j i n ip)
    (nr : ProcessView.nr (traceWith e sig b) j = 23) :
    Resume.PrefixPlan e sig ProcessFilePool.Tick (j+1) (traceWith e sig b (j+1))
      (fun m d => ProcessFileBytes.Stopped w e sig b j i m d ∨ CommitStop w e sig b j i ip m d) := by
  have hw := entry.here.boot.1
  apply ((endPlan resolve validate entry call nr).map (Q := ProcessFilePool.Tick)
    (fun _ _ _ _ _ hit => bodyTick hw hit)).bind
  intro m d done
  rcases done with fail | accepted
  · apply ((stopPlan safe entry call fail).toPrefix.map (Q := ProcessFilePool.Tick)
      (fun _ _ _ _ _ hit => pidTick hw (.inr hit.1.1.1.1) hit.2.1)).weaken
    exact fun ans => .inl ans
  exact .here (.inr accepted.1)

end Kernel.Proofs.Direct.ProcessFiles.Exec
