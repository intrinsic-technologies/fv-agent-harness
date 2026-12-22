import Harness.Proofs.ProcessPinned
import Kernel.Proofs.ProcessSwitchReplies
import Kernel.Proofs.ProcessSwitchAnswerReturns
import Kernel.Proofs.ProcessForkReply

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 750000
set_option backward.isDefEq.lazyWhnfCore true

namespace Harness.Proofs.ProcessWorkspace.StartView
open Kernel.Spec.Platform Kernel.Spec.World Kernel.Spec.Guarantees Kernel.Proofs.Direct
open Kernel.Spec.Execution (SignalSchedule)
open Kernel.Proofs.Checked.Execution (traceWith)
open Kernel.Proofs.Direct.NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)
open Kernel.Proofs.Direct.SlotModel.SysTransition (IssuedCall)

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b d : PlatformState} {i : Fin 16} {j n t l : Nat} {ip result : Addr}

private theorem descriptorWaiting
    (pk : RunGuardCold.Altered.Pick w e sig b j n i ip result 1 t d)
    (ready : RunGuardCold.AnswerReady w e sig b (Assembly.Slice.UserResources w) i result t d)
    (tables : Frame BootPT.area (traceWith e sig b j).cpu.external d.cpu.external)
    (issued : Frame (UserState.Reads i) (traceWith e sig b j).cpu.external
      (traceWith e sig b (j+1)).cpu.external) :
    ProcessSwitch.Waiting w e sig b j i ip result 1 j d := by
  obtain ⟨_,a,pre,src,body⟩ := pk.post.route
  have rest : Frame BootPT.area a.cpu.external d.cpu.external :=
    fun p hp => (tables p hp).trans (src.frame p (Inputs.tables hp)).symm
  have tail := SlotModel.ProcessRun.fork_low_reads pk.call.env pk.entry.boot.1
    (body.map fun _ _ _ _ _ step => step.kernel) rest i
  have reads := issued.trans ((ProcessFiles.pidReads pk.call.env pk.entry.boot.1 pre i).trans tail)
  exact ProcessSwitch.Waiting.answerReady pk.call.start pk.post.answer ready reads

private theorem descriptorAnswer
    (entry : PhysicalEntry LiveQueueVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip)
    (num : (regRax (traceWith e sig b j).cpu).toNat = 5 ∨
      (regRax (traceWith e sig b j).cpu).toNat = 28)
    (lt : j < l) (user : (traceWith e sig b l).cpu.CPL = 3) :
    ∃ t d r, j < t ∧ t ≤ l ∧ ProcessSwitch.Waiting w e sig b j i ip r 1 j d ∧
      RunGuardCold.AnswerReady w e sig b (Assembly.Slice.UserResources w) i r t d := by
  have hw := entry.here.boot.1
  have issued : Frame (UserState.Reads i) (traceWith e sig b j).cpu.external
      (traceWith e sig b (j+1)).cpu.external := by
    rintro p (slot | page | desc)
    · rw [call.call.result]
      exact SlotModel.SysTransition.callSlot hw entry.src.user.cpu.conditions.precise e
        (sig j) n ip i p slot
    · exact entry.log.frame p (.inr (.inr (.inl page.1)))
    exact entry.log.frame p (.inr (.inl ⟨desc.1,Nat.lt_of_lt_of_le desc.2 (by decide)⟩))
  have chk := (entry.log.user entry.src.user.cpu.ready.slot.user.cpl).1
  have handler := ProcessSwitch.handlerEntry entry
  rcases num with close | dup
  · have nr : regRax (traceWith e sig b j).cpu = 5 := BitVec.eq_of_toNat_eq close
    obtain ⟨_,_,path⟩ := SlotModel.FsRecovery.SysClose.Replay.closeTyped call entry.src nr
    have phys := NetRun.DenialVisit.ordinaryCallPlan handler (NetRun.DenialVisit.debugProtection entry.here.boot) path fun s => s
    obtain ⟨t,d,jt,tl,_,_,_,_,pre,body,len,run⟩ :=
      ProcessSwitch.byUser phys (fun s => s.priv) rfl entry.here.covered lt user
    obtain ⟨r,post⟩ := run.post call entry.src pre body len nr
    have pk : RunGuardCold.Altered.Pick w e sig b j n i ip r 1 t d :=
      ⟨entry.here,entry.src,chk,call,post⟩
    have ready := pk.ready (by decide) (run.resources call entry.src pre body post.tables)
    exact ⟨t,d,r,by omega,tl,descriptorWaiting pk ready run.tables issued,ready⟩
  have nr : regRax (traceWith e sig b j).cpu = 28 := BitVec.eq_of_toNat_eq dup
  obtain ⟨_,_,path⟩ := SlotModel.FsRun.Dup2.Reap.dup2Typed entry.here entry.src chk call nr
  have phys := NetRun.DenialVisit.ordinaryCallPlan handler (NetRun.DenialVisit.debugProtection entry.here.boot) path fun s => s.2
  obtain ⟨t,d,jt,tl,_,_,r,pk,res,kept⟩ :=
    ProcessSwitch.byUser phys (fun s => s.priv) rfl entry.here.covered lt user
  have ready := pk.ready (R := Assembly.Slice.UserResources w) (by decide) res
  exact ⟨t,d,r,by omega,tl,descriptorWaiting pk ready
    (SlotModel.FsRun.Dup2.Dup2Keep.tables kept) issued,ready⟩

theorem closeDupAtNext (cuts : ProcessSwitch.ImageCuts) (boot : Booted pin w e b)
    (cov : Kernel.Spec.Execution.CoveredPrefix e sig b l)
    (next : ProcessView.Next (Kernel.Spec.Execution.traceWith e sig b) i j l)
    (call : ProcessView.Call pin (Kernel.Spec.Execution.traceWith e sig b) i j)
    (num : ProcessView.nr (Kernel.Spec.Execution.traceWith e sig b) j = 5 ∨
      ProcessView.nr (Kernel.Spec.Execution.traceWith e sig b) j = 28) :
    ProcessView.Unchanged i (Kernel.Spec.Execution.traceWith e sig b j)
      (Kernel.Spec.Execution.traceWith e sig b l) := by
  obtain ⟨entry,_,_,issued⟩ := ProcessBoundary.issued boot (cov.mono next.order) call
  have sim := ProcessBoundary.replay (sig := sig) boot
  have user := (ProcessBoundary.visit boot cov next.stop).2.user.cpu.ready.slot.user.cpl
  unfold ProcessView.nr at num
  rw [sim.state (cov.mono (Nat.le_of_lt next.order))] at num
  obtain ⟨t,d,r,jt,tl,wait,ready⟩ := descriptorAnswer entry issued num next.order user
  obtain ⟨_,land,reads,_⟩ := cuts.answerReturns wait ready jt tl cov next
  exact land.unchanged sim (Nat.le_of_lt next.order) reads

end Harness.Proofs.ProcessWorkspace.StartView
