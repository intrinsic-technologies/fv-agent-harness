import Kernel.Proofs.UserCopyCallerPollFresh
import Kernel.Proofs.UserCopyCallerFinish

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold.Fresh.VisitPoll
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.NetRun.DenialVisit
open SlotModel.SysTransition (IssuedCall PollTickX PollTickS)
open SlotModel.Borrow.Poll (Stage PollExit pollJ Stack reap_retryPollKept)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {j n : Nat} {i : Fin 16} {ip : Addr}

theorem repliedFilterChecked (entry : PhysicalEntry VisitInvariant w e sig b j i)
    (call : IssuedCall w e sig b j i n ip) (nr : regRax (traceWith e sig b j).cpu = 30) :
    ∃ cost, 0 < cost ∧ Resume.PlanCost e sig (CopyGuard.PhysicalTick VisitInvariant w e sig b)
      cost (j+1) (traceWith e sig b (j+1)) (fun t z => j+1+cost ≤ t ∧
        RepliedW w e sig b j i ip t z ∧
        Frame (Window 0x62a9c0 22) (traceWith e sig b j).cpu.external z.cpu.external) := by
  obtain ⟨c0,first⟩ := CopyGuard.entryPlan entry call (cost := 183) (by rw [nr]; decide)
  obtain ⟨m,path⟩ := RunGuardCold.Cost.bindVariable first.history
    (S := fun t z => RepliedW w e sig b j i ip t z ∧
      Frame (Window 0x62a9c0 22) (traceWith e sig b j).cpu.external z.cpu.external) (by
    rintro l h ⟨whole,_,active,req,hm,k,a,pre,ent,hist,_,rd,kc,kp,dk,x,y,fresh,hd,mt⟩
    have span := whole.map (Q := PhysicalTick VisitInvariant w e sig b) (fun _ _ _ _ _ s => s.1)
    have cut := entry.cut span
    obtain ⟨dev,reg⟩ := VisitRead.handlerDevice entry call pre ent hist fresh hd mt
    rw [nr] at req hd
    have start := prepare entry.src call cut hm pre ent hist rd kc kp fresh hd mt
    have body : ∃ nb, Resume.PlanCost e sig (CopyGuard.PhysicalTick VisitInvariant w e sig b) nb l h
        (fun t z => Span e sig (PollTickX w e sig b (pollJ i)) l h t z ∧
          Stage w e h (PollExit i 0x123ff18 0x200cae (Direct.HighCert.mask w (view h))) t z) := by
      by_cases zero : i = 0
      · subst i
        obtain ⟨nb,plan⟩ :=
          Kernel.Proofs.CopyTrack.Kernel.Proofs.Direct.RunGuardCold.Fresh.VisitPoll.serviceBody
            (sig := sig) (l := l) b call.env cut.boot.1 start
        exact ⟨nb,physicalBodyChecked entry.src cut active dev reg start.trap req plan
          (fun hit => hit) (fun ne => (ne rfl).elim)⟩
      obtain ⟨nb,plan⟩ :=
        Kernel.Proofs.CopyTrack.Kernel.Proofs.Direct.RunGuardCold.Fresh.VisitPoll.nonzeroBody
          (sig := sig) (l := l) b call.env cut.boot.1 start zero
      refine ⟨nb,physicalBodyChecked entry.src cut active dev reg start.trap req plan (fun hit => hit.drop) ?_⟩
      intro _ u edge hit back
      exact PollTickS.access cut.boot edge hit back
    obtain ⟨nb,plan⟩ := body
    refine ⟨nb,plan.weaken ?_⟩
    rintro t z ⟨ticks,stage⟩
    have stack : Stack 0x123ff18 := ⟨by decide,by decide⟩
    have kept := (freshEnd rd.world kc (ticks.map fun _ _ _ _ _ hit => hit.drop) stage).2
    exact ⟨replyOf entry.src call pre ent hist rd kc kp dk fresh hd mt ticks stage,
      (VisitWrite.dispatchFilter ent fresh hd mt).trans
        (kept.mono fun _ hp => reap_retryPollKept stack (.inl hp))⟩)
  exact ⟨c0+183+m,by omega,path.history.weaken fun out => ⟨out.2.1,out.2.2⟩⟩

end Kernel.Proofs.Direct.RunGuardCold.Fresh.VisitPoll

namespace Kernel.Proofs.Direct.RunGuardCold.Fresh.VisitPoll
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.NetRun.DenialVisit
open Assembly.Slice (MayPark RetryNumber)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000
set_option pp.structureInstances false

theorem _root_.Kernel.Proofs.Direct.CopyGuard.pollQueue : CopyGuard.QueueRow (fun r _ _ _ => r = 30) MayPark := by
  intro w e sig b j i n ip entry call ok source
  have nr : regRax (traceWith e sig b j).cpu = 30 := BitVec.eq_of_toNat_eq (by simpa using ok)
  have prev := entry.backedVisit.forgetBacking
  obtain ⟨cost,pos,first⟩ := repliedFilterChecked prev call nr
  obtain ⟨m,path⟩ := RunGuardCold.Cost.bindVariable first.history
    (S := fun t d => MayPark w e sig b j i t d ∧ Transfer (traceWith e sig b) j t ∧
      ParkLocal (traceWith e sig b) t d ∧ QueueCut e sig b t d) (by
    rintro l c ⟨whole,_,long,rp,filter⟩
    have span := whole.map (Q := PhysicalTick VisitInvariant w e sig b) (fun _ _ _ _ _ s => s.1)
    have cut := prev.cut span
    obtain ⟨frame,queue⟩ := queuesAtReply entry source rp
    by_cases block : (view c).regs[0] = KernelObjects.Dispatch.kBlock
    · have chk := (entry.log.user entry.src.user.cpu.ready.slot.user.cpl).1
      have ready := rp.blocked entry.here entry.src chk call pos long
        (by rw [nr]; unfold RetryNumber; decide) block
      have prior := entry.freshLocal span rp.ready.core.priv ready.runnable frame filter
      have tr := replyTransfer entry.src nr rp cut.actual
      obtain ⟨p,_,park⟩ := VisitWrite.parkQueueChecked entry call span ready tr prior queue
      exact ⟨p,park.weaken fun out => ⟨.inr out.1,out.2⟩⟩
    have act := cut.actual
    subst c
    obtain ⟨dev,reg⟩ := replyDevice prev call rp
    have raw := Kernel.Proofs.CopyFsReply.Kernel.Proofs.Direct.RunGuardCold.Fresh.VisitStatPath.replyLeafPlan
      (l := l) (sig := sig) call.env rp.reply rp.top rp.state block rp.ready rp.kernel
    have physical := VisitWrite.replySuffix cut entry.src.user.cpu.ready.slot.user.cpl dev reg raw
    refine ⟨14,physical.weaken ?_⟩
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
