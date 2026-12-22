import Kernel.Proofs.PortCodecMacFeatures
import Kernel.Proofs.NicExecCommandRss

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicExec.Admin
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Registry NicAdmin.Submit
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 320000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y z : PlatformState} {i j k l h t start : Nat} {regs r : Regs}
  {sp ptr dst ret p : Addr} {root : Ram}

theorem Entered.runLogged (p : Entered w e sig b t regs start h ret i x)
    (hb : Booted pin w e b) (lo : 5 ≤ h) (hi : h < 9)
    (known : ret = 0x208f91 ∨ ret = 0x209028 ∨ ret = 0x20909d ∨ ret = 0x209134)
    (acc : Frame (nicFixed w) root x.cpu.external) :
    Resume.Plan e sig (CommandStep w e sig) i x (fun j y =>
      Frame (nicFixed w) root y.cpu.external ∧
      (Failed w e sig b t regs j y ∨ Completed w e sig b t regs start h i x j y)) := by
  have cur := p.cursor
  have ready : Ready h x := ⟨by omega,by omega,cur.pre,by intro; omega,by intro; omega,
    cur.marks,cur.caller.events,cur.caller.admin,cur.caller.aenq⟩
  obtain ⟨_,entry,_,_⟩ := p.cmd.entry
  have run := ready.runOrdinary (sig := sig) (i := i) hb.2.1 p.cmd.call entry.rsi (by decide)
    entry.cx cur.caller.report.session.nonzero (by decide)
  refine run.bind ?_
  intro j y q
  have fr := q.frame (.inr (.inl rfl)) (by decide) (by decide)
  have held := acc.trans (fixed fr)
  by_cases ax : y.cpu.GPR[0].setWidth 32 = 0
  · obtain ⟨⟨_,resume,_,_⟩,_⟩ := p.cmd.returned q.call
    have stop := Queue.returnFailure (Queue.failureJoinString (sig := sig) (i := j)
      hb.2.1 resume ax known)
    apply (stop.plan.map (Q := CommandStep w e sig)
      (fun _ _ _ _ _ u => .guarded u)).weaken
    rintro k z ⟨span,_,retired,down⟩
    refine ⟨held.trans span.fixed,?_⟩
    exact Or.inl (q.failure hb cur fr span down.ready
      ((down.regs 4 (by decide) (by decide)).trans retired.sp) down.pc)
  obtain ⟨next,data⟩ := q.advance hb cur fr ax
  exact .here ⟨held,.inr ⟨next,q.call,ax,data⟩⟩

theorem Cursor.reenterLogged {cost : Nat} {prior : Addr}
    (p : Cursor w e sig b t regs start h i x) (hb : Booted pin w e b)
    (bound : h < 13) (base : r[14] = 0xa8000040)
    (plan : Resume.PlanCost e sig (PC.protect (Guarded w e sig)) cost i x
      (fun _ y => EntryRestore.Handoff.StringStep x y ∧
        Queue.Reentered w e r prior (request h) ret x y))
    (acc : Frame (nicFixed w) root x.cpu.external) :
    Resume.PlanCost e sig (CommandStep w e sig) cost i x
      (fun j y => Frame (nicFixed w) root y.cpu.external ∧ Entered w e sig b t regs start h ret j y) := by
  apply ((Queue.reentry plan).map (Q := CommandStep w e sig)
    (fun _ _ _ _ _ u => .guarded u)).weaken
  rintro j y ⟨span,entry⟩
  have cmd := entry.command (h := h) span hb.1 p.caller.tail bound
  rw [base] at cmd
  exact ⟨acc.trans span.fixed,p.queue hb span cmd.call.ready,cmd⟩

theorem Entered.txCqLogged (p : Entered w e sig b t regs start 5 0x208f91 i x)
    (hb : Booted pin w e b)
    (acc : Frame (nicFixed w) root x.cpu.external) :
    Resume.Plan e sig (CommandStep w e sig) i x (fun j y =>
      Frame (nicFixed w) root y.cpu.external ∧
      (Failed w e sig b t regs j y ∨ Entered w e sig b t regs start 6 0x209028 j y)) := by
  refine (p.runLogged hb (by decide) (by decide) (.inl rfl) acc).bind ?_
  rintro j y ⟨held,down | q⟩
  · exact .here ⟨held,.inl down⟩
  obtain ⟨⟨_,back,bp,base⟩,copy⟩ := p.cmd.returned q.back
  have next := q.cursor.reenterLogged (ret := 0x209028) hb (by decide) base
    (Queue.nextTxSqString (m := y.cpu.external) hb.2.1 back bp q.ax q.reply (copy q.ax)) held
  exact next.plan.weaken fun entry => ⟨entry.1,.inr entry.2⟩

theorem Entered.txSqLogged (p : Entered w e sig b t regs start 6 0x209028 i x)
    (hb : Booted pin w e b)
    (acc : Frame (nicFixed w) root x.cpu.external) :
    Resume.Plan e sig (CommandStep w e sig) i x (fun j y =>
      Frame (nicFixed w) root y.cpu.external ∧
      (Failed w e sig b t regs j y ∨ Entered w e sig b t regs start 7 0x20909d j y)) := by
  refine (p.runLogged hb (by decide) (by decide) (.inr (.inl rfl)) acc).bind ?_
  rintro j y ⟨held,down | q⟩
  · exact .here ⟨held,.inl down⟩
  obtain ⟨⟨_,back,bp,base⟩,copy⟩ := p.cmd.returned q.back
  have next := q.cursor.reenterLogged (ret := 0x20909d) hb (by decide) base
    (Queue.nextRxCqString (m := y.cpu.external) hb.2.1 back bp q.ax q.reply (copy q.ax)) held
  exact next.plan.weaken fun entry => ⟨entry.1,.inr entry.2⟩

theorem Entered.rxCqLogged (p : Entered w e sig b t regs start 7 0x20909d i x)
    (hb : Booted pin w e b)
    (acc : Frame (nicFixed w) root x.cpu.external) :
    Resume.Plan e sig (CommandStep w e sig) i x (fun j y =>
      Frame (nicFixed w) root y.cpu.external ∧
      (Failed w e sig b t regs j y ∨ Entered w e sig b t regs start 8 0x209134 j y)) := by
  refine (p.runLogged hb (by decide) (by decide) (.inr (.inr (.inl rfl))) acc).bind ?_
  rintro j y ⟨held,down | q⟩
  · exact .here ⟨held,.inl down⟩
  obtain ⟨⟨_,back,bp,base⟩,copy⟩ := p.cmd.returned q.back
  have next := q.cursor.reenterLogged (ret := 0x209134) hb (by decide) base
    (Queue.nextRxSqString (m := y.cpu.external) hb.2.1 back bp q.ax q.reply (copy q.ax)) held
  exact next.plan.weaken fun entry => ⟨entry.1,.inr entry.2⟩

def AtRss (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState)
    (t : Nat) (regs : Regs) (start k : Nat) (z : PlatformState) : Prop :=
  ∃ r : Regs, Cursor w e sig b t regs start 10 k z ∧ r[5] = 0x123ffd0 ∧
    Resume.PlanCost e sig (PC.protect (AdminCheck w e sig)) 560 k z
      (Queue.PostedRss w e sig b r k z)

theorem Returned.postLogged (out : Returned w e sig 0x123fde8 0x123fe30 0x123fdf0 0x20a044 9 i x j y)
    (hb : Booted pin w e b) (cur : Cursor w e sig b t regs start 9 i x)
    (call : Queue.RssCall w e sig b r k z i x)
    (bp : r[5] = 0x123ffd0) (base : r[14] = 0xa8000040)
    (acc : Frame (nicFixed w) root x.cpu.external) :
    Resume.Plan e sig (CommandStep w e sig) j y (fun l a =>
      Frame (nicFixed w) root a.cpu.external ∧
      (Failed w e sig b t regs l a ∨ AtRss w e sig b t regs start l a)) := by
  have fr := out.frame (.inr (.inl rfl)) (by decide) (by decide)
  have held := acc.trans (fixed fr)
  by_cases ax : y.cpu.GPR[0].setWidth 32 = 0
  · have stop := Queue.returnFailure (call.failed (i := j) hb.2.1 out.call.ready
      out.call.pc out.call.sp out.stack ax)
    apply (stop.plan.map (Q := CommandStep w e sig)
      (fun _ _ _ _ _ u => .guarded u)).weaken
    rintro l d ⟨span,_,done,down⟩
    refine ⟨held.trans span.fixed,?_⟩
    exact Or.inl (out.failure hb cur fr span down.ready
      ((down.regs 4 (by decide) (by decide)).trans done.sp) down.pc)
  obtain ⟨next,_⟩ := out.advance hb cur fr ax
  have pre := next.caller
  have prep := pre.rx.prepare pre.zero next.pre.layout.rx
    ⟨next.pre.layout.live,next.pre.layout.rss rfl⟩ next.pre.idle next.pre.layout.txProgrammed
  have plan := call.post hb.2.1 hb out.call.ready out.call.pc out.call.sp out.stack ax base
    pre.counters prep pre.events pre.tx pre.mac
  exact .here ⟨held,.inr ⟨r,next,bp,plan⟩⟩

theorem Cursor.finishLogged (p : Cursor w e sig b t regs start 9 i x) (hb : Booted pin w e b)
    (entry : Queue.RssEntered w e sig b t regs r i x j y)
    (bp : r[5] = 0x123ffd0) (base : r[14] = 0xa8000040)
    (acc : Frame (nicFixed w) root y.cpu.external) :
    Resume.Plan e sig (CommandStep w e sig) j y (fun l a =>
      Frame (nicFixed w) root a.cpu.external ∧
      (Failed w e sig b t regs l a ∨ AtRss w e sig b t regs start l a)) := by
  have pos := p.rss hb entry
  obtain ⟨_,_,_,_,_,rss⟩ := entry.caller.entry
  obtain ⟨_,_,args,_⟩ := rss.entry
  have ready : Ready 9 y := ⟨by decide,by decide,pos.pre,by intro; omega,fun _ => rss.zero,
    pos.marks,pos.caller.events,pos.caller.admin,pos.caller.aenq⟩
  have run := ready.runOrdinary (sig := sig) (i := j) hb.2.1 entry.command args.rsi (by decide)
    args.cx pos.caller.report.session.nonzero (by decide)
  refine run.bind ?_
  intro l d out
  exact out.postLogged hb pos entry.caller bp base acc

theorem Entered.rxSqLogged (p : Entered w e sig b t regs start 8 0x209134 i x)
    (hb : Booted pin w e b)
    (acc : Frame (nicFixed w) root x.cpu.external) :
    Resume.Plan e sig (CommandStep w e sig) i x (fun l a =>
      Frame (nicFixed w) root a.cpu.external ∧
      (Failed w e sig b t regs l a ∨ AtRss w e sig b t regs start l a)) := by
  refine (p.runLogged hb (by decide) (by decide) (.inr (.inr (.inr rfl))) acc).bind ?_
  rintro j y ⟨held,down | q⟩
  · exact .here ⟨held,.inl down⟩
  obtain ⟨⟨prior,back,bp,base⟩,copy⟩ := p.cmd.returned q.back
  have next := Queue.rssOrdinary (m := y.cpu.external) hb.2.1 back q.cursor.caller.rx
    q.ax q.reply (copy q.ax) q.cursor.caller.events
  refine next.plan.bind ?_
  rintro k z ⟨out,ctrl,credits⟩
  obtain ⟨after,hist,call⟩ := out.advance hb q.cursor.caller ctrl
  exact q.cursor.finishLogged (r := prior) hb ⟨call,after,out,hist,ctrl,credits⟩ bp base
    (held.trans out.fixed)

theorem Start.toRss (s : Start w e sig b t regs r i x) (hb : Booted pin w e b)
    (pre : RunGuardCold.AdminPrefix w e sig b i x) (tables : UserRun.TableFrame b x) :
    Resume.Plan e sig (CommandStep w e sig) i x (fun l a =>
      Frame (nicFixed w) x.cpu.external a.cpu.external ∧
      (Failed w e sig b t regs l a ∨ AtRss w e sig b t regs i l a)) := by
  refine (s.queuesLogged hb pre tables).bind ?_
  rintro j y ⟨held,down | txCq⟩
  · exact .here ⟨held,.inl down⟩
  refine (txCq.txCqLogged hb held).bind ?_
  rintro k z ⟨held,down | txSq⟩
  · exact .here ⟨held,.inl down⟩
  refine (txSq.txSqLogged hb held).bind ?_
  rintro l d ⟨held,down | rxCq⟩
  · exact .here ⟨held,.inl down⟩
  refine (rxCq.rxCqLogged hb held).bind ?_
  rintro a v ⟨held,down | rxSq⟩
  · exact .here ⟨held,.inl down⟩
  exact rxSq.rxSqLogged hb held

end Kernel.Proofs.Direct.NicExec.Admin
