import Kernel.Proofs.ProcessSwitchRows
import Kernel.Proofs.VisitPollQueue
import Kernel.Proofs.VisitWriteFreshLocalAnswer

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessSwitch
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.PageTable
open RunGuardCold
open SlotModel.Schedule (stateWord modeAddr Parked ParkedBytes HeldBytes held_answer
  WakeOutside wakeRam wake_outside Rechecked roundSlot)
open SlotModel.SysTransition (IssuedAt AnswerWords BlockedAt procWord stateCell state_field
  raxCell rax_field)
open ProcessRun (field field_load fieldAddr field_nat lm)

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 610000

open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits VisitInvariant)
open SlotModel.SysTransition (IssuedCall)
open Assembly.Slice (RetryNumber)
open Kernel.Proofs.KernelObjects.Dispatch (kBlock)

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x : PlatformState} {k l j n : Nat} {i : Fin 16} {ip : Addr}

theorem SavedIssue.atWideReply (issue : IssuedAt w e (traceWith e sig b) j i ip)
    (rp : Fresh.RepliedW w e sig b j i ip k x) (p : Blocked.Ready w e sig b i j k x) :
    SavedIssue w e sig b j i ip (regRax (traceWith e sig b j).cpu) 1 x := by
  obtain ⟨_,d,_,entry,_,_,keep,_,_,_,words⟩ := rp.route
  have guards := Fresh.FreshKeepW.guards
    ((entry.frame.mono (Q := Fresh.FreshKeepW i) fun _ hp => hp.1.1).trans keep)
  refine ⟨issue,?_,ProcessRun.role_eq (off := 692) (guards.mono fun _ hp => .inr hp) i
    (by decide) (by decide),p.runnable,p.peers.mode⟩
  have regs : (view d).regs = (view (traceWith e sig b (j+1))).regs := entry.regs
  intro q hq
  have word := words q hq
  rw [regs] at word
  by_cases ax : q = 14
  · subst q
    have saved : procWord i x.cpu.external 14 =
        SlotModel.SysTransition.trapWord (view (traceWith e sig b (j+1))).regs 14 := word.read
    rw [ite_eq_left rfl,← p.retry.ax,saved]
    exact word
  rw [ite_eq_right ax]
  exact word

theorem blockWideTrace (issue : IssuedAt w e (traceWith e sig b) j i ip)
    (rp : Fresh.RepliedW w e sig b j i ip k x) (p : Blocked.Ready w e sig b i j k x) :
    Resume.PlanCost e sig (Fresh.VisitWrite.BlockTick w e sig) 16 k x (fun l y =>
      ParkedCaller w e sig b i l y ∧
      SavedIssue w e sig b j i ip (regRax (traceWith e sig b j).cpu) 2 y ∧ Frames i x y) := by
  have run : memLoad x.cpu.external (stateCell i) 32 = 1 := by
    rw [state_field]
    exact p.runnable
  have nr : memLoad x.cpu.external (raxCell i) 64 ≠ 6 := by
    rw [rax_field]
    change procWord i x.cpu.external 14 ≠ 6
    rw [p.retry.ax]
    intro six
    have el := p.retry.eligible
    rw [six] at el
    revert el
    unfold Assembly.Slice.RetryNumber
    decide
  apply (Fresh.VisitWrite.blockPlan (sig := sig) (l := k) p.boot.2.1 p.selected p.reply
    p.ret run p.block nr).history.weaken
  rintro l y ⟨path,_,sel,kept,data,store⟩
  have raw := path.map (Q := Blocked.Tick w e sig) fun _ _ _ _ _ s => s.raw
  have mx := raw.fold (fun _ z => z.cpu.MXCSR = x.cpu.MXCSR) rfl
    fun _ _ _ _ prev _ hit => hit.mxcsr.trans prev
  exact ⟨Blocked.scanBlocked p.waitingScan raw sel kept data mx store p.runnable p.saved p.retry,
    (SavedIssue.atWideReply issue rp p).block store,Frames.block p.selected.ready sel.ready raw store⟩

theorem pollCut (entry : PhysicalEntry LiveQueueVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip)
    (nr : regRax (traceWith e sig b j).cpu = 30)
    (lt : j < l) (user : (traceWith e sig b l).cpu.CPL = 3) :
    CallCut w e sig b j i ip l := by
  have physical : PhysicalEntry VisitInvariant w e sig b j i :=
    (LiveReplay.Checked.Kernel.Proofs.Direct.NetRun.DenialVisit.PhysicalEntry.serviceEntry
      entry).backedVisit.forgetBacking
  obtain ⟨_,pos,plan⟩ := Fresh.VisitPoll.repliedFilter physical call nr
  obtain ⟨t,c,long,hi,path,actual,_,rp,_⟩ :=
    byUser plan (fun step => step.priv) rfl entry.here.covered lt user
  have chk := (entry.log.user entry.src.user.cpu.ready.slot.user.cpl).1
  obtain ⟨_,a,_,ent,_,_,keep,_,_,_,words⟩ := rp.route
  have atC := (path.traced (b₀ := b) rfl entry.here.covered).1
  have frame : Frame (Fresh.FreshKeepW i) (traceWith e sig b j).cpu.external c.cpu.external :=
    (ent.frame.mono fun _ hp => hp.1.1).trans keep
  by_cases block : (view c).regs[0] = kBlock
  · have ready := rp.blocked entry.here entry.src chk call pos long
      (by rw [nr]; unfold RetryNumber; decide) block
    obtain ⟨m,d,lo,upper,_,_,park,saved,fr⟩ := byUser (blockWideTrace call.start rp ready)
      (fun s => s.raw.kernel.priv.1) actual atC hi user
    exact ⟨m,d,by omega,upper,
      fun _ ne _ => ((Fresh.FreshKeepW.held frame ne).trans (fr.peer _ ne)).mono fun _ hp => hp.held,.inl ⟨park,saved⟩⟩
  have ans := Fresh.VisitWrite.replyPlan (sig := sig) (l := t) call.env rp.reply rp.top
    rp.state block rp.ready rp.kernel
  obtain ⟨m,d,lo,upper,_,_,out⟩ :=
    byUser ans (fun s => s.1.1.kernel.priv.1) actual atC hi user
  obtain ⟨⟨r,ready⟩,_⟩ := Fresh.VisitPoll.answerStop physical call nr rp pos long out
  obtain ⟨_,_,_,_,_,_,z,_,tram,mt⟩ := out
  have tail := Fresh.VisitWrite.replyKeep tram mt
  have fr : Frame (Fresh.FreshKeepW i) (traceWith e sig b j).cpu.external d.cpu.external :=
    frame.trans (tail.mono fun _ hp => hp.1)
  have guards := Fresh.FreshKeepW.guards fr
  have current : AnswerWords i (view (traceWith e sig b (j+1))) (view c).regs[0] d.cpu.external := by
    have written : AnswerWords i (view a) (view c).regs[0] z.ram := by
      rw [tram]
      exact SlotModel.SysTransition.answer_write words _
    intro q hq
    have word := (written.transfer mt.mem) q hq
    rw [show (view a).regs = (view (traceWith e sig b (j+1))).regs from ent.regs] at word
    exact word
  obtain ⟨_,prior⟩ := ready.words
  have result := current.result.read.symm.trans prior.result.read
  rw [result] at current
  exact ⟨m,d,by omega,upper,fun _ ne _ => (Fresh.FreshKeepW.held fr ne).mono fun _ hp => hp.held,
    .inr ⟨r,ready,call.start,current,ProcessRun.role_eq (off := 692)
      (guards.mono fun _ hp => .inr hp) i (by decide) (by decide),ready.runnable,ready.peers.mode⟩⟩

end Kernel.Proofs.Direct.ProcessSwitch
