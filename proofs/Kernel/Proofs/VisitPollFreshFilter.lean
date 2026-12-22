import Kernel.Proofs.FamilyVectorsPollReap
import Kernel.Proofs.VisitWriteFreshLocalAnswer
import Kernel.Proofs.VisitPollFreshNonzero
import Kernel.Proofs.VisitReadFreshAccess
import Kernel.Proofs.VisitPollFreshReply
import Kernel.Proofs.VisitWriteFreshBlock

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold.Fresh.VisitPoll
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.NetRun.DenialVisit
open SlotModel.SysTransition (IssuedCall PollTickX PollTickS)
open SlotModel.Borrow.Poll (Stage PollExit pollJ Stack reap_retryPollKept)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {j n : Nat} {i : Fin 16} {ip : Addr}

theorem repliedFilter (entry : PhysicalEntry VisitInvariant w e sig b j i)
    (call : IssuedCall w e sig b j i n ip) (nr : regRax (traceWith e sig b j).cpu = 30) :
    ∃ cost, 0 < cost ∧ Resume.PlanCost e sig (PhysicalTick VisitInvariant w e sig b)
      cost (j+1) (traceWith e sig b (j+1)) (fun t z => j+1+cost ≤ t ∧
        RepliedW w e sig b j i ip t z ∧
        Frame (Window 0x62a9c0 22) (traceWith e sig b j).cpu.external z.cpu.external) := by
  obtain ⟨c0,first⟩ := VisitRead.entryPlan entry call (cost := 183) fun o => routedPoll o nr
  obtain ⟨m,path⟩ := RunGuardCold.Cost.bindVariable first.history
    (S := fun t z => RepliedW w e sig b j i ip t z ∧
      Frame (Window 0x62a9c0 22) (traceWith e sig b j).cpu.external z.cpu.external) (by
    rintro l h ⟨span,_,req,hm,k,a,pre,ent,hist,_,rd,kc,kp,dk,x,y,fresh,hd,mt⟩
    have cut := entry.cut span
    obtain ⟨dev,reg⟩ := VisitRead.handlerDevice entry call pre ent hist fresh hd mt
    rw [nr] at req hd
    have start := prepare entry.src call cut hm pre ent hist rd kc kp fresh hd mt
    have body : ∃ nb, Resume.PlanCost e sig (PhysicalTick VisitInvariant w e sig b) nb l h
        (fun t z => Span e sig (PollTickX w e sig b (pollJ i)) l h t z ∧
          Stage w e h (PollExit i 0x123ff18 0x200cae (Direct.HighCert.mask w (view h))) t z) := by
      by_cases zero : i = 0
      · subst i
        obtain ⟨nb,plan⟩ := serviceBody (sig := sig) (l := l) b call.env cut.boot.1 start
        exact ⟨nb,physicalBody entry.src cut dev reg start.trap req plan
          (fun hit => hit) (fun ne => (ne rfl).elim)⟩
      obtain ⟨nb,plan⟩ := nonzeroBody (sig := sig) (l := l) b call.env cut.boot.1 start zero
      refine ⟨nb,physicalBody entry.src cut dev reg start.trap req plan (fun hit => hit.drop) ?_⟩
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
