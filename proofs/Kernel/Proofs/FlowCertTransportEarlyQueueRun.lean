import Kernel.Proofs.FlowCertTransportEarlyQueueNext
import Kernel.Proofs.FlowCertTransportEarlyQueueFirst
import Kernel.Proofs.NicExecCommandQueues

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
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y z d c a b₀ : PlatformState} {i j k l t u h n : Nat}

variable {regs r : Regs} {start : Nat} {sp ptr dst ret : Addr}

theorem runQueueKept (p : NicExec.Admin.Entered w e sig b t regs start h ret i x)
    (hb : Booted pin w e b) (lo : 5 ≤ h) (hi : h < 9)
    (known : ret = 0x208f91 ∨ ret = 0x209028 ∨ ret = 0x20909d ∨ ret = 0x209134) :
    Resume.Plan e sig (Kept (Assembly.Tick w e sig b)) i x (fun j y =>
      NicExec.Admin.Failed w e sig b t regs j y ∨ NicExec.Admin.Completed w e sig b t regs start h i x j y) := by
  have cur := p.cursor
  have ready : NicExec.Admin.Ready h x := ⟨by omega,by omega,cur.pre,by intro; omega,by intro; omega,
    cur.marks,cur.caller.events,cur.caller.admin,cur.caller.aenq⟩
  obtain ⟨_,entry,_,_⟩ := p.cmd.entry
  have run := commandRunKept (sig := sig) (i := i) ready hb.2.1 p.cmd.call entry.rsi (by decide)
    entry.cx cur.caller.report.session.nonzero (by decide)
  refine (run.map (Q := Kept (Assembly.Tick w e sig b)) (fun _ _ _ _ _ u => u.relabel (.nicRead u.logged.1))).bind ?_
  intro j y q
  have fr := q.frame (.inr (.inl rfl)) (by decide) (by decide)
  by_cases ax : y.cpu.GPR[0].setWidth 32 = 0
  · obtain ⟨⟨_,resume,_,_⟩,_⟩ := p.cmd.returned q.call
    have stop := returnFailureKept (failureJoinStringKept (sig := sig) (i := j)
      hb.2.1 resume ax known)
    apply (stop.plan.map (Q := Kept (Assembly.Tick w e sig b)) (fun _ _ _ _ _ u => u.relabel (.nicGuarded u.logged.1))).weaken
    rintro k z ⟨span,_,retired,down⟩
    exact Or.inl (q.failure hb cur fr span down.ready
      ((down.regs 4 (by decide) (by decide)).trans retired.sp) down.pc)
  obtain ⟨next,data⟩ := q.advance hb cur fr ax
  exact .here (.inr ⟨next,q.call,ax,data⟩)

theorem runTxCqKept (p : NicExec.Admin.Entered w e sig b t regs start 5 0x208f91 i x)
    (hb : Booted pin w e b) :
    Resume.Plan e sig (Kept (Assembly.Tick w e sig b)) i x (fun j y =>
      NicExec.Admin.Failed w e sig b t regs j y ∨ NicExec.Admin.Entered w e sig b t regs start 6 0x209028 j y) := by
  refine (runQueueKept p hb (by decide) (by decide) (.inl rfl)).bind ?_
  rintro j y (down | q)
  · exact .here (.inl down)
  have next := commandAfterTxCqKept p.cmd q.back hb q.cursor.caller q.ax q.reply
  exact next.plan.weaken fun call =>
    .inr ⟨q.cursor.queue hb call.caller call.current.ready,call.command⟩

theorem runTxSqKept (p : NicExec.Admin.Entered w e sig b t regs start 6 0x209028 i x)
    (hb : Booted pin w e b) :
    Resume.Plan e sig (Kept (Assembly.Tick w e sig b)) i x (fun j y =>
      NicExec.Admin.Failed w e sig b t regs j y ∨ NicExec.Admin.Entered w e sig b t regs start 7 0x20909d j y) := by
  refine (runQueueKept p hb (by decide) (by decide) (.inr (.inl rfl))).bind ?_
  rintro j y (down | q)
  · exact .here (.inl down)
  have next := commandAfterTxSqKept p.cmd q.back hb q.cursor.caller q.ax q.reply
  exact next.plan.weaken fun call =>
    .inr ⟨q.cursor.queue hb call.caller call.current.ready,call.command⟩

theorem runRxCqKept (p : NicExec.Admin.Entered w e sig b t regs start 7 0x20909d i x)
    (hb : Booted pin w e b) :
    Resume.Plan e sig (Kept (Assembly.Tick w e sig b)) i x (fun j y =>
      NicExec.Admin.Failed w e sig b t regs j y ∨ NicExec.Admin.Entered w e sig b t regs start 8 0x209134 j y) := by
  refine (runQueueKept p hb (by decide) (by decide) (.inr (.inr (.inl rfl)))).bind ?_
  rintro j y (down | q)
  · exact .here (.inl down)
  have next := commandAfterRxCqKept p.cmd q.back hb q.cursor.caller q.ax q.reply
  exact next.plan.weaken fun call =>
    .inr ⟨q.cursor.queue hb call.caller call.current.ready,call.command⟩

end Kernel.Proofs.Direct.NetRun.Early
