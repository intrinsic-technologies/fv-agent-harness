import Kernel.Proofs.FlowCertTransportEarlyRssReturn
import Kernel.Proofs.NicExecCommands
import Kernel.Proofs.QueueBootTxSeat
import Kernel.Proofs.FlowCertTransportEarlyQueueRun

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NetRun.Early
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Registry
open EntryRestore.Handoff (StringStep)
open NicExec NicExec.Admin NicAdmin.Submit
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 600000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y z d c a b₀ : PlatformState} {i j k l t u h n : Nat}

variable {regs r : Regs} {start : Nat}

theorem returnedPostKept (out : NicExec.Admin.Returned w e sig 0x123fde8 0x123fe30 0x123fdf0 0x20a044 9 i x j y)
    (hb : Booted pin w e b) (cur : NicExec.Admin.Cursor w e sig b t regs start 9 i x)
    (call : Queue.RssCall w e sig b r k z i x)
    (bp : r[5] = 0x123ffd0) (base : r[14] = 0xa8000040) :
    Resume.Plan e sig (Kept (Assembly.Tick w e sig b)) j y (NicExec.Admin.Outcome w e sig b t regs start) := by
  have fr := out.frame (.inr (.inl rfl)) (by decide) (by decide)
  by_cases ax : y.cpu.GPR[0].setWidth 32 = 0
  · have stop := returnFailureKept (rssFailedKept (i := j) call hb.2.1 out.call.ready
      out.call.pc out.call.sp out.stack ax)
    apply (stop.plan.map (Q := Kept (Assembly.Tick w e sig b))
      (fun _ _ _ _ _ u => u.relabel (.nicGuarded u.logged.1))).weaken
    rintro l d ⟨span,_,done,down⟩
    exact Or.inl (out.failure hb cur fr span down.ready
      ((down.regs 4 (by decide) (by decide)).trans done.sp) down.pc)
  obtain ⟨next,_⟩ := out.advance hb cur fr ax
  have pre := next.caller
  have prep := pre.rx.prepare pre.zero next.pre.layout.rx
    ⟨next.pre.layout.live,next.pre.layout.rss rfl⟩ next.pre.idle next.pre.layout.txProgrammed
  have plan := rssPostKept call hb.2.1 hb out.call.ready out.call.pc out.call.sp out.stack ax base
    pre.counters prep pre.events pre.tx pre.mac
  apply ((pcHistory plan).plan.map (Q := Kept (Assembly.Tick w e sig b))
    (fun _ _ _ _ _ u => u.relabel (.nicAdmin u.logged.1))).weaken
  rintro l d ⟨path,_,post⟩
  exact Or.inr ⟨j,y,r,next,post,path,bp⟩

theorem finishRssKept (p : NicExec.Admin.Cursor w e sig b t regs start 9 i x) (hb : Booted pin w e b)
    (entry : Queue.RssEntered w e sig b t regs r i x j y)
    (bp : r[5] = 0x123ffd0) (base : r[14] = 0xa8000040) :
    Resume.Plan e sig (Kept (Assembly.Tick w e sig b)) j y (NicExec.Admin.Outcome w e sig b t regs start) := by
  have pos := p.rss hb entry
  obtain ⟨_,_,_,_,_,rss⟩ := entry.caller.entry
  obtain ⟨_,_,args,_⟩ := rss.entry
  have ready : NicExec.Admin.Ready 9 y := ⟨by decide,by decide,pos.pre,by intro; omega,fun _ => rss.zero,
    pos.marks,pos.caller.events,pos.caller.admin,pos.caller.aenq⟩
  have run := commandRunKept (sig := sig) (i := j) ready hb.2.1 entry.command args.rsi (by decide)
    args.cx pos.caller.report.session.nonzero (by decide)
  refine (run.map (Q := Kept (Assembly.Tick w e sig b)) (fun _ _ _ _ _ u => u.relabel (.nicRead u.logged.1))).bind ?_
  intro l d out
  exact returnedPostKept out hb pos entry.caller bp base

theorem runRxSqKept (p : NicExec.Admin.Entered w e sig b t regs start 8 0x209134 i x)
    (hb : Booted pin w e b) :
    Resume.Plan e sig (Kept (Assembly.Tick w e sig b)) i x (NicExec.Admin.Outcome w e sig b t regs start) := by
  refine (runQueueKept p hb (by decide) (by decide) (.inr (.inr (.inr rfl)))).bind ?_
  rintro j y (down | q)
  · exact .here (.inl down)
  obtain ⟨⟨prior,back,bp,base⟩,copy⟩ := p.cmd.returned q.back
  have next := rssCommandKept (m := y.cpu.external) hb q.cursor.caller back q.ax q.reply (copy q.ax)
  exact next.plan.bind fun entry => finishRssKept q.cursor hb entry bp base

theorem commandsKept (s : NicExec.Admin.Start w e sig b t regs r i x) (hb : Booted pin w e b)
    (pre : RunGuardCold.AdminPrefix w e sig b i x) (tables : UserRun.TableFrame b x) :
    Resume.Plan e sig (Kept (Assembly.Tick w e sig b)) i x (NicExec.Admin.Outcome w e sig b t regs i) := by
  refine (queuesKept s hb pre tables).bind ?_
  rintro j y (down | txCq)
  · exact .here (.inl down)
  refine (runTxCqKept txCq hb).bind ?_
  rintro k z (down | txSq)
  · exact .here (.inl down)
  refine (runTxSqKept txSq hb).bind ?_
  rintro l d (down | rxCq)
  · exact .here (.inl down)
  refine (runRxCqKept rxCq hb).bind ?_
  rintro a v (down | rxSq)
  · exact .here (.inl down)
  exact runRxSqKept rxSq hb

end Kernel.Proofs.Direct.NetRun.Early
