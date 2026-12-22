import Kernel.Proofs.VisitPollQueueReply
import Kernel.Proofs.VisitWriteQueue

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold.Fresh.VisitPoll
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.NetRun.DenialVisit
open Assembly.Slice (MayPark RetryNumber)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000
set_option pp.structureInstances false

theorem pollQueue : QueueRow (fun r _ _ _ => r = 30) MayPark := by
  intro w e sig b j i n ip entry call ok source
  have nr : regRax (traceWith e sig b j).cpu = 30 := BitVec.eq_of_toNat_eq (by simpa using ok)
  have prev := entry.backedVisit.forgetBacking
  obtain ⟨cost,pos,first⟩ := repliedFilter prev call nr
  obtain ⟨m,path⟩ := RunGuardCold.Cost.bindVariable first.history
    (S := fun t d => MayPark w e sig b j i t d ∧ Transfer (traceWith e sig b) j t ∧
      ParkLocal (traceWith e sig b) t d ∧ QueueCut e sig b t d) (by
    rintro l c ⟨span,_,long,rp,filter⟩
    have cut := prev.cut span
    obtain ⟨frame,queue⟩ := queuesAtReply entry source rp
    by_cases block : (view c).regs[0] = KernelObjects.Dispatch.kBlock
    · have chk := (entry.log.user entry.src.user.cpu.ready.slot.user.cpl).1
      have ready := rp.blocked entry.here entry.src chk call pos long
        (by rw [nr]; unfold RetryNumber; decide) block
      have prior := entry.freshLocal span rp.ready.core.priv ready.runnable frame filter
      have tr := replyTransfer entry.src nr rp cut.actual
      obtain ⟨p,_,park⟩ := VisitWrite.parkQueue entry call span ready tr prior queue
      exact ⟨p,park.weaken fun out => ⟨.inr out.1,out.2⟩⟩
    have act := cut.actual
    subst c
    obtain ⟨dev,reg⟩ := replyDevice prev call rp
    have cal := (cut.extra ⟨j,cut.order,entry.src.user.cpu.ready.slot.user.cpl⟩).calibrated
    have plan := VisitWrite.replyPlan (sig := sig) (l := l) call.env rp.reply rp.top rp.state
      block rp.ready rp.kernel
    have physical := leafPlan (H := VisitInvariant) (P := HistKept) cut.boot cut.covered dev reg
      cut.balance cal cut.held (fun _ edge hit => Leaf.preserve cut.boot edge hit) plan
    refine ⟨14,physical.history.weaken ?_⟩
    rintro t d ⟨tail,_,out⟩
    obtain ⟨⟨r,ans⟩,tr⟩ := answerStop prev call nr rp pos long out
    obtain ⟨reply,_,_,_,_,_,_,_,tram,mt⟩ := out
    have saved := VisitWrite.replyKeep tram mt
    have ff := VisitWrite.replyFilter tram mt
    exact ⟨.inl ⟨r,ans⟩,tr,entry.freshLocal (span.trans tail) ans.selected.ready.core.priv
      ans.runnable (frame.trans (saved.mono fun _ hp => hp.1)) (filter.trans ff),
      VisitWrite.replyQueue cut.boot queue reply tram mt⟩)
  exact ⟨cost+m,by omega,path⟩

end Kernel.Proofs.Direct.RunGuardCold.Fresh.VisitPoll
