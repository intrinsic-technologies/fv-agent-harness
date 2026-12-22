import Kernel.Proofs.ProcessFileBlocksPark
import Kernel.Proofs.ProcessFilesOpenEffectRow
import Kernel.Proofs.ProcessSwitchReplies
import Kernel.Proofs.VisitPollFreshFilter

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFiles.Regular
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open NetRun.DenialVisit (PhysicalTick VisitInvariant)
open ProcessSwitch (handlerEntry byUser)
open SlotModel.SysTransition (PollTickX PollTickS)
open SlotModel.Borrow.Poll (Stage PollExit pollJ RetryPollKept retryPollKept_tables retryPollKept_intro)
open SlotModel.Schedule (WakeOutside stateWord)
open SlotModel.SysSeek (ReadByte)
open RunGuardCold.Fresh (toEntry freshEnd)
open RunGuardCold.Fresh.VisitRead (entryPlan)
open RunGuardCold.Fresh.VisitPoll (routedPoll prepare serviceBody nonzeroBody physicalBody replyOf)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

theorem pollAccount {P : Ram → Prop} (frame : Framed P) (saved : ReplyFrame P)
    (bodyFrame : ∀ {i m n}, Frame (RetryPollKept 0x123ff18 i) m n → P m → P n)
    (store : ∀ {i m n}, Frame (WakeOutside i) m n →
      stateWord m i = 1 → stateWord n i = 2 → P m → P n)
    (answer : AfterAnswer P) (park : AfterPark P) : CallRow P (fun r => r = 30) := by
  intro w e sig b j i n ip last original call num cov next old
  have nr : regRax (traceWith e sig b j).cpu = 30 := BitVec.eq_of_toNat_eq num
  have entry := handlerEntry original
  obtain ⟨_,front⟩ := entryPlan entry call (cost := 183) fun o => routedPoll o nr
  obtain ⟨l,h,lo,hi,span,_,req,hm,k,a,pre,ent,hist,_,rd,kc,kp,dk,x,y,fresh,hd,mt⟩ :=
    byUser front (fun s => s.priv) rfl entry.here.covered next.order next.user
  have cut := entry.cut span
  obtain ⟨dev,reg⟩ := RunGuardCold.Fresh.VisitRead.handlerDevice entry call pre ent hist fresh hd mt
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
  obtain ⟨_,plan⟩ := body
  obtain ⟨t,z,mid,upper,_,atZ,ticks,stage⟩ :=
    byUser plan (fun s => s.priv) cut.actual cut.covered hi next.user
  have kept := (freshEnd rd.world kc (ticks.map fun _ _ _ _ _ hit => hit.drop) stage).2
  have rp := replyOf entry.src call pre ent hist rd kc kp dk fresh hd mt ticks stage
  have first := frame (ent.frame.mono fun _ hp => FsRun.Records.input hp) old
  have updated := bodyFrame (i := i) kept (saved (i := i) (toEntry fresh hd mt) first)
  by_cases block : (view z).regs[0] = KernelObjects.Dispatch.kBlock
  · have chk := (entry.log.user entry.src.user.cpu.ready.slot.user.cpl).1
    have ready := rp.blocked (cost := 1) entry.here entry.src chk call (by decide)
      (by omega) (by rw [nr]; unfold Assembly.Slice.RetryNumber; decide) block
    exact parkReady store park original ready cov next (by omega) upper updated
  subst z
  exact wide saved answer original call cov next upper rp block (by omega) updated

theorem pollRow {P : Ram → Prop} (read : ∀ {m n}, Frame ReadByte m n → P m → P n)
    (saved : ReplyFrame P) (wake : WakeFrame P) (answer : AfterAnswer P) (park : AfterPark P) :
    CallRow P (fun r => r = 30) := by
  refine pollAccount ?_ saved ?_ (fun fr _ _ old => wake fr old) answer park
  · intro m n fr old
    refine read (fr.mono ?_) old
    rintro p (tab | row)
    · exact tab.records
    exact ⟨by omega,by omega⟩
  intro i m n fr old
  have stack : SlotModel.Borrow.Poll.Stack 0x123ff18 := ⟨by decide,by decide⟩
  refine read (fr.mono ?_) old
  rintro p (tab | row)
  · exact retryPollKept_tables stack tab
  exact retryPollKept_intro stack (.inl (by omega)) fun v hit => by have := v.isLt; omega

end Kernel.Proofs.Direct.ProcessFiles.Regular
