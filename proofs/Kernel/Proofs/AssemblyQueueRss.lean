import Kernel.Proofs.QueueBootTxSeat
import Kernel.Proofs.AssemblyQueueCreate

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicExec.Queue
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Registry EntryRestore.Handoff
open Kernel.Proofs.Direct.EgressRun (BootCq)
set_option autoImplicit false

structure RssStages (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) : Prop where
  enter {i t : Nat} {x : PlatformState} {regs r : Regs} {m : Ram}
    (hb : Booted pin w e b) (start : AtCaller w e sig b t regs 9 i x)
    (back : FlowCert.SubmitResume w e FlowCert.rxSqBytes r 0x209134 x)
    (ax : x.cpu.GPR[0].setWidth 32 ≠ 0)
    (reply : FlowCert.SqReply 8 0x1044 m) (copy : FlowCert.QueueCopy 8 m x.cpu.external)
    (src : BootCq e sig b i x) :
    Resume.PlanCost e sig (Assembly.Tick w e sig b) 545 i x (fun j y =>
      RssEntered w e sig b t regs r i x j y ∧ BootCq e sig b j y)
  post {t l i : Nat} {a d x : PlatformState} {r : Regs} (call : RssCall w e sig b r t a l d)
    (he : EnvValid c6iMetalLayout e) (hb : Booted pin w e b) (ready : NicBar.Ready w e x)
    (pc : x.cpu.RIP = 0x20a044) (sp : x.cpu.GPR[4] = 0x123fdf0)
    (kept : Frame (Window 0x123fe70 32) d.cpu.external x.cpu.external)
    (ax : x.cpu.GPR[0].setWidth 32 ≠ 0) (base : r[14] = 0xa8000040)
    (counters : Counters x.cpu.external) (prep : RunService.Preparing e sig b i x)
    (events : NicBar.EventState 0 false x) (tx : EgressRun.BeforeTx e sig b i x)
    (mac : EgressRun.Adopted w e sig b i) (src : BootCq e sig b i x) :
    Resume.PlanCost e sig (PC.protect (AdminCheck w e sig)) 560 i x
      (fun j y => PostedRss w e sig b r i x j y ∧ BootCq e sig b j y)

end Kernel.Proofs.Direct.NicExec.Queue

namespace Kernel.Proofs.Direct.NicExec.Admin
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Registry NicAdmin.Submit
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 320000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y z : PlatformState} {i j k l h t start : Nat} {regs r : Regs}
  {ret : Addr}

open Kernel.Proofs.Direct.EgressRun (BootCq)

def OutcomeCq (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (t : Nat) (regs : Regs) (start k : Nat) (z : PlatformState) : Prop :=
  CoveredFailure w e sig b t regs k z ∨
  ∃ i x r, Cursor w e sig b t regs start 10 i x ∧ Queue.PostedRss w e sig b r i x k z ∧
    Span e sig (PC.protect (NicExec.AdminCheck w e sig)) i x k z ∧ r[5] = 0x123ffd0 ∧
    BootCq e sig b k z ∧ RunIngress.BootCoverage e sig b i

theorem Returned.postCq (out : Returned w e sig 0x123fde8 0x123fe30 0x123fdf0 0x20a044 9 i x j y)
    (stages : Queue.RssStages w e sig b) (hb : Booted pin w e b)
    (cur : Cursor w e sig b t regs start 9 i x) (ring : CqPrefix e sig b i x)
    (cmd : Call w e 0x123fde8 0x123fe30 0x20a044 9 FlowCert.queueBytes x)
    (call : Queue.RssCall w e sig b r k z i x)
    (bp : r[5] = 0x123ffd0) (base : r[14] = 0xa8000040) :
    Resume.Plan e sig (Assembly.Tick w e sig b) j y (OutcomeCq w e sig b t regs start) := by
  have current := ring.returned hb out cur cmd
  have fr := out.frame (.inr (.inl rfl)) (by decide) (by decide)
  by_cases ax : y.cpu.GPR[0].setWidth 32 = 0
  · have stop := Queue.returnFailure (call.failed (i := j) hb.2.1 out.call.ready
      out.call.pc out.call.sp out.stack ax)
    apply (stop.plan.map (Q := Assembly.Tick w e sig b)
      (fun _ _ _ _ _ u => .nicGuarded u.1)).weaken
    rintro l d ⟨span,_,done,down⟩
    exact Or.inl (current.failed span (out.failure hb cur fr span down.ready
      ((down.regs 4 (by decide) (by decide)).trans done.sp) down.pc))
  obtain ⟨next,_⟩ := out.advance hb cur fr ax
  have pre := next.caller
  have prep := pre.rx.prepare pre.zero next.pre.layout.rx
    ⟨next.pre.layout.live,next.pre.layout.rss rfl⟩ next.pre.idle next.pre.layout.txProgrammed
  have plan := stages.post call hb.2.1 hb out.call.ready out.call.pc out.call.sp out.stack ax base
    pre.counters prep pre.events pre.tx pre.mac current.cq
  apply (plan.history.plan.map (Q := Assembly.Tick w e sig b)
    (fun _ _ _ _ _ u => .nicAdmin u.1)).weaken
  rintro l d ⟨path,_,post,after⟩
  exact Or.inr ⟨j,y,r,next,post,path,bp,after,current.prior⟩

theorem Cursor.finishCq (p : Cursor w e sig b t regs start 9 i x) (hb : Booted pin w e b)
    (stages : Queue.RssStages w e sig b) (entry : Queue.RssEntered w e sig b t regs r i x j y)
    (ring : CqPrefix e sig b j y)
    (bp : r[5] = 0x123ffd0) (base : r[14] = 0xa8000040) :
    Resume.Plan e sig (Assembly.Tick w e sig b) j y (OutcomeCq w e sig b t regs start) := by
  have pos := p.rss hb entry
  obtain ⟨_,_,_,_,_,rss⟩ := entry.caller.entry
  obtain ⟨_,_,args,_⟩ := rss.entry
  have ready : Ready 9 y := ⟨by decide,by decide,pos.pre,by intro; omega,fun _ => rss.zero,
    pos.marks,pos.caller.events,pos.caller.admin,pos.caller.aenq⟩
  have run := ready.run (sig := sig) (i := j) hb.2.1 entry.command args.rsi (by decide)
    args.cx pos.caller.report.session.nonzero (by decide)
  refine (run.map (Q := Assembly.Tick w e sig b) (fun _ _ _ _ _ u => .nicRead u.1)).bind ?_
  intro l d out
  exact out.postCq stages hb pos ring entry.command entry.caller bp base

theorem Entered.rxSqRing (p : Entered w e sig b t regs start 8 0x209134 i x)
    (tf : CqPrefix e sig b i x) (hb : Booted pin w e b) (stages : Queue.RssStages w e sig b) :
    Resume.Plan e sig (Assembly.Tick w e sig b) i x (OutcomeCq w e sig b t regs start) := by
  refine (p.runCq tf hb (by decide) (by decide) (.inr (.inr (.inr rfl)))).bind ?_
  rintro j y (down | ⟨q,tq⟩)
  · exact .here (.inl down)
  obtain ⟨⟨prior,back,bp,base⟩,copy⟩ := p.cmd.returned q.back
  have next := stages.enter (m := y.cpu.external) hb q.cursor.caller back q.ax q.reply (copy q.ax) tq.cq
  exact next.plan.bind fun entry =>
    q.cursor.finishCq hb stages entry.1 (tq.rss entry.1.caller entry.2 q.cursor.pre) bp base

theorem Start.commandsCq (s : Start w e sig b t regs r i x) (hb : Booted pin w e b)
    (pre : RunGuardCold.AdminPrefix w e sig b i x) (tables : UserRun.TableFrame b x)
    (ring : CqPrefix e sig b i x) (stages : Queue.RssStages w e sig b) :
    Resume.Plan e sig (Assembly.Tick w e sig b) i x
      (OutcomeCq w e sig b t regs i) := by
  refine (s.queuesCq hb pre tables ring).bind ?_
  rintro j y (down | ⟨txCq,f1⟩)
  · exact .here (.inl down)
  refine (txCq.txCqRing f1 hb).bind ?_
  rintro k z (down | ⟨txSq,f2⟩)
  · exact .here (.inl down)
  refine (txSq.txSqRing f2 hb).bind ?_
  rintro l d (down | ⟨rxCq,f3⟩)
  · exact .here (.inl down)
  refine (rxCq.rxCqRing f3 hb).bind ?_
  rintro a v (down | ⟨rxSq,f4⟩)
  · exact .here (.inl down)
  exact rxSq.rxSqRing f4 hb stages

end Kernel.Proofs.Direct.NicExec.Admin
