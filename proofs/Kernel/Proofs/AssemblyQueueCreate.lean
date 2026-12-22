import Kernel.Proofs.AssemblyQueueFeatures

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
  {ret : Addr}

theorem Entered.runCq (p : Entered w e sig b t regs start h ret i x)
    (tf : CqPrefix e sig b i x)
    (hb : Booted pin w e b) (lo : 5 ≤ h) (hi : h < 9)
    (known : ret = 0x208f91 ∨ ret = 0x209028 ∨ ret = 0x20909d ∨ ret = 0x209134) :
    Resume.Plan e sig (Assembly.Tick w e sig b) i x (fun j y =>
      CoveredFailure w e sig b t regs j y ∨ (Completed w e sig b t regs start h i x j y ∧
        CqPrefix e sig b j y)) := by
  have cur := p.cursor
  have ready : Ready h x := ⟨by omega,by omega,cur.pre,by intro; omega,by intro; omega,
    cur.marks,cur.caller.events,cur.caller.admin,cur.caller.aenq⟩
  obtain ⟨_,entry,_,_⟩ := p.cmd.entry
  have run := ready.run (sig := sig) (i := i) hb.2.1 p.cmd.call entry.rsi (by decide)
    entry.cx cur.caller.report.session.nonzero (by decide)
  refine (run.map (Q := Assembly.Tick w e sig b) (fun _ _ _ _ _ u => .nicRead u.1)).bind ?_
  intro j y q
  have current := tf.returned hb q cur p.cmd.call
  have fr := q.frame (.inr (.inl rfl)) (by decide) (by decide)
  by_cases ax : y.cpu.GPR[0].setWidth 32 = 0
  · obtain ⟨⟨_,resume,_,_⟩,_⟩ := p.cmd.returned q.call
    have stop := Queue.returnFailure (Queue.failureJoinString (sig := sig) (i := j)
      hb.2.1 resume ax known)
    apply (stop.plan.map (Q := Assembly.Tick w e sig b) (fun _ _ _ _ _ u => .nicGuarded u.1)).weaken
    rintro k z ⟨span,_,retired,down⟩
    exact Or.inl (current.failed span (q.failure hb cur fr span down.ready
      ((down.regs 4 (by decide) (by decide)).trans retired.sp) down.pc))
  obtain ⟨next,data⟩ := q.advance hb cur fr ax
  exact .here (.inr ⟨⟨next,q.call,ax,data⟩,current⟩)

theorem Entered.txCqRing (p : Entered w e sig b t regs start 5 0x208f91 i x)
    (tf : CqPrefix e sig b i x) (hb : Booted pin w e b) :
    Resume.Plan e sig (Assembly.Tick w e sig b) i x (fun j y =>
      CoveredFailure w e sig b t regs j y ∨ (Entered w e sig b t regs start 6 0x209028 j y ∧
        CqPrefix e sig b j y)) := by
  refine (p.runCq tf hb (by decide) (by decide) (.inl rfl)).bind ?_
  rintro j y (down | ⟨q,tq⟩)
  · exact .here (.inl down)
  have next := p.cmd.afterTxCq q.back hb q.cursor.caller q.ax q.reply
  exact next.plan.weaken fun call =>
    .inr ⟨⟨q.cursor.queue hb call.caller call.current.ready,call.command⟩,
      tq.caller hb call.caller⟩

theorem Entered.txSqRing (p : Entered w e sig b t regs start 6 0x209028 i x)
    (tf : CqPrefix e sig b i x) (hb : Booted pin w e b) :
    Resume.Plan e sig (Assembly.Tick w e sig b) i x (fun j y =>
      CoveredFailure w e sig b t regs j y ∨ (Entered w e sig b t regs start 7 0x20909d j y ∧
        CqPrefix e sig b j y)) := by
  refine (p.runCq tf hb (by decide) (by decide) (.inr (.inl rfl))).bind ?_
  rintro j y (down | ⟨q,tq⟩)
  · exact .here (.inl down)
  have next := p.cmd.afterTxSq q.back hb q.cursor.caller q.ax q.reply
  exact next.plan.weaken fun call =>
    .inr ⟨⟨q.cursor.queue hb call.caller call.current.ready,call.command⟩,
      tq.caller hb call.caller⟩

theorem Entered.rxCqRing (p : Entered w e sig b t regs start 7 0x20909d i x)
    (tf : CqPrefix e sig b i x) (hb : Booted pin w e b) :
    Resume.Plan e sig (Assembly.Tick w e sig b) i x (fun j y =>
      CoveredFailure w e sig b t regs j y ∨ (Entered w e sig b t regs start 8 0x209134 j y ∧
        CqPrefix e sig b j y)) := by
  refine (p.runCq tf hb (by decide) (by decide) (.inr (.inr (.inl rfl)))).bind ?_
  rintro j y (down | ⟨q,tq⟩)
  · exact .here (.inl down)
  have next := p.cmd.afterRxCq q.back hb q.cursor.caller q.ax q.reply
  exact next.plan.weaken fun call =>
    .inr ⟨⟨q.cursor.queue hb call.caller call.current.ready,call.command⟩,
      tq.caller hb call.caller⟩

end Kernel.Proofs.Direct.NicExec.Admin
