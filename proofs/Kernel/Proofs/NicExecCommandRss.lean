import Kernel.Proofs.QueueBootTxSeat
import Kernel.Proofs.NicExecCommandQueues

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
  {sp ptr dst ret p : Addr} {m n : Ram}

theorem Cursor.rss (p : Cursor w e sig b t regs start 9 i x) (hb : Booted pin w e b)
    (entry : Queue.RssEntered w e sig b t regs r i x j y) :
    Cursor w e sig b t regs start 9 j y := by
  obtain ⟨k,z,plain,_,dma,_⟩ := entry.caller.entry
  let P : Check := fun l a c o =>
    PC.protect (NicAdmin.ReadCheck w e sig) l a c o ∧ o.mmioWrites = []
  have path : Span e sig P i x j y :=
    (plain.map (Q := P) fun _ _ _ _ _ u =>
      ⟨⟨.inl u.1,u.2⟩,u.1.1.tracked.quiet.2.2⟩).trans
        (dma.map fun _ _ _ _ _ u => ⟨⟨.inr (.inl u.1),u.2⟩,u.1.1.live.quiet.2.2⟩)
  have held := p.pre.through p.caller.events.dma path fun u => u.2
  have quiet : Span e sig EgressRun.QuietTx i x j y := by
    apply path.map
    intro _ _ _ _ _ u
    unfold EgressRun.QuietTx Tx.txDoorbellWrites
    simp only [u.2,List.filter_nil]
  have hist := p.trail.advance hb p.caller.tx p.caller.mac
    (path.map fun _ _ _ _ _ u => u.1) quiet entry.control.trace entry.caller.fixed
  exact ⟨entry.current,hist.1,p.marks.frame entry.pages.2.1,held,fun le =>
    entry.credits.trans (p.credit le)⟩

theorem Returned.stack (out : Returned w e sig 0x123fde8 0x123fe30 0x123fdf0 0x20a044 9 i x j y) :
    Frame (Window 0x123fe70 32) x.cpu.external y.cpu.external := by
  apply out.call.frame.mono
  intro a ha
  unfold Window at ha
  refine ⟨protectedOfWorkspace out.call.ready.cpu.world (by unfold Workspace; omega),
    ?_,⟨?_,?_⟩,?_,?_⟩
  · change ¬ Window 0x123fd88 96 a
    unfold Window
    omega
  · change ¬ Window 0x123fe30 2 a
    unfold Window
    omega
  · intro eq
    subst a
    exact (by decide : ¬ (0x123fe70 ≤ (0x123fe30 + 3 : Addr).toNat ∧
      (0x123fe30 + 3 : Addr).toNat < 0x123fe70 + 32)) ha
  · change ¬ Window 0x123fdf0 64 a
    unfold Window
    omega
  · unfold Window
    omega

theorem Returned.post (out : Returned w e sig 0x123fde8 0x123fe30 0x123fdf0 0x20a044 9 i x j y)
    (hb : Booted pin w e b) (cur : Cursor w e sig b t regs start 9 i x)
    (call : Queue.RssCall w e sig b r k z i x)
    (bp : r[5] = 0x123ffd0) (base : r[14] = 0xa8000040) :
    Resume.Plan e sig (Assembly.Tick w e sig b) j y (Outcome w e sig b t regs start) := by
  have fr := out.frame (.inr (.inl rfl)) (by decide) (by decide)
  by_cases ax : y.cpu.GPR[0].setWidth 32 = 0
  · have stop := Queue.returnFailure (call.failed (i := j) hb.2.1 out.call.ready
      out.call.pc out.call.sp out.stack ax)
    apply (stop.plan.map (Q := Assembly.Tick w e sig b)
      (fun _ _ _ _ _ u => .nicGuarded u.1)).weaken
    rintro l d ⟨span,_,done,down⟩
    exact Or.inl (out.failure hb cur fr span down.ready
      ((down.regs 4 (by decide) (by decide)).trans done.sp) down.pc)
  obtain ⟨next,_⟩ := out.advance hb cur fr ax
  have pre := next.caller
  have prep := pre.rx.prepare pre.zero next.pre.layout.rx
    ⟨next.pre.layout.live,next.pre.layout.rss rfl⟩ next.pre.idle next.pre.layout.txProgrammed
  have plan := call.post hb.2.1 hb out.call.ready out.call.pc out.call.sp out.stack ax base
    pre.counters prep pre.events pre.tx pre.mac
  apply (plan.history.plan.map (Q := Assembly.Tick w e sig b)
    (fun _ _ _ _ _ u => .nicAdmin u.1)).weaken
  rintro l d ⟨path,_,post⟩
  exact Or.inr ⟨j,y,r,next,post,path,bp⟩

theorem Cursor.finish (p : Cursor w e sig b t regs start 9 i x) (hb : Booted pin w e b)
    (entry : Queue.RssEntered w e sig b t regs r i x j y)
    (bp : r[5] = 0x123ffd0) (base : r[14] = 0xa8000040) :
    Resume.Plan e sig (Assembly.Tick w e sig b) j y (Outcome w e sig b t regs start) := by
  have pos := p.rss hb entry
  obtain ⟨_,_,_,_,_,rss⟩ := entry.caller.entry
  obtain ⟨_,_,args,_⟩ := rss.entry
  have ready : Ready 9 y := ⟨by decide,by decide,pos.pre,by intro; omega,fun _ => rss.zero,
    pos.marks,pos.caller.events,pos.caller.admin,pos.caller.aenq⟩
  have run := ready.run (sig := sig) (i := j) hb.2.1 entry.command args.rsi (by decide)
    args.cx pos.caller.report.session.nonzero (by decide)
  refine (run.map (Q := Assembly.Tick w e sig b) (fun _ _ _ _ _ u => .nicRead u.1)).bind ?_
  intro l d out
  exact out.post hb pos entry.caller bp base

end Kernel.Proofs.Direct.NicExec.Admin
