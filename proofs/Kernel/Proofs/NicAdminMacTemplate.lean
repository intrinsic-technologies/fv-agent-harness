import Kernel.Proofs.NicExecCommands
import Kernel.Proofs.QueueBootTxSeat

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
  {sp ptr dst ret p : Addr} {m n m₀ : Ram}

omit [Kernel.Proofs.NetworkConfig] in
theorem template_protected (hw : valid w) (hp : Window 0x62a9c0 22 p) : NicAdmin.Protected w p := by
  apply protectedOfWorkspace hw
  unfold Window at hp
  unfold Workspace
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem template_caller (hw : valid w) (fr : Frame (CallerByte w) m n) :
    Frame (Window 0x62a9c0 22) m n :=
  fr.mono fun _ hp => ⟨template_protected hw hp,by unfold Window at hp ⊢; omega,
    by unfold Window at hp ⊢; omega⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem template_callerKept (hw : valid w) (fr : Frame (Queue.callerKept w) m n) :
    Frame (Window 0x62a9c0 22) m n :=
  fr.mono fun _ hp => ⟨(template_protected hw hp).1,by unfold Window at hp ⊢; omega⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem template_kept (hw : valid w) (fr : Frame (Features.Kept w) m n) :
    Frame (Window 0x62a9c0 22) m n :=
  fr.mono fun _ hp => ⟨(template_protected hw hp).1,by unfold Window at hp ⊢; omega,
    by unfold Window at hp ⊢; omega⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem template_protectedFrame (hw : valid w) (fr : Frame (NicAdmin.Protected w) m n) :
    Frame (Window 0x62a9c0 22) m n :=
  fr.mono fun _ hp => template_protected hw hp

omit [Kernel.Proofs.NetworkConfig] in
theorem template_rss (hw : valid w)
    (fr : Frame (fun p => Resume.StableByte w p ∧ FlowCert.queueOutside p) m n) :
    Frame (Window 0x62a9c0 22) m n :=
  fr.mono fun _ hp => ⟨(template_protected hw hp).1,by
    unfold FlowCert.queueOutside Window
    unfold Window at hp
    omega⟩

def CursorT (m₀ : Ram) (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (t : Nat) (regs : Regs) (start h i : Nat) (x : PlatformState) : Prop :=
  Cursor w e sig b t regs start h i x ∧ Frame (Window 0x62a9c0 22) m₀ x.cpu.external

theorem CursorT.feature (p : CursorT m₀ w e sig b t regs start h i x) (hb : Booted pin w e b)
    (span : Features.SpanAt w e sig r i x j y) : CursorT m₀ w e sig b t regs start h j y :=
  ⟨p.1.feature hb span,p.2.trans (template_kept hb.1 span.frame)⟩

theorem CursorT.queue (p : CursorT m₀ w e sig b t regs start h i x) (hb : Booted pin w e b)
    (span : Queue.CallerSpan w e sig i x j y) (ready : NicBar.Ready w e y) :
    CursorT m₀ w e sig b t regs start h j y :=
  ⟨p.1.queue hb span ready,p.2.trans (template_callerKept hb.1 span.frame)⟩

theorem CursorT.paid (p : CursorT m₀ w e sig b t regs start 4 i x) (hb : Booted pin w e b)
    (out : Features.Paid w e sig r i x j y) :
    CursorT m₀ w e sig b t regs start 4 j y ∧ y.nic.dev.ctrl.credits = 16 :=
  ⟨⟨(p.1.paid hb out).1,p.2.trans (template_protectedFrame hb.1 out.frame)⟩,(p.1.paid hb out).2⟩

theorem CursorT.rss (p : CursorT m₀ w e sig b t regs start 9 i x) (hb : Booted pin w e b)
    (entry : Queue.RssEntered w e sig b t regs r i x j y) :
    CursorT m₀ w e sig b t regs start 9 j y :=
  ⟨p.1.rss hb entry,p.2.trans (template_rss hb.1 entry.caller.frame)⟩

theorem Returned.advanceT (q : Returned w e sig sp ptr dst ret h i x j y)
    (hb : Booted pin w e b) (p : CursorT m₀ w e sig b t regs start h i x)
    (fr : Frame (CallerByte w) x.cpu.external y.cpu.external)
    (ax : y.cpu.GPR[0].setWidth 32 ≠ 0) :
    CursorT m₀ w e sig b t regs start (h+1) j y ∧ payload h y.cpu.external :=
  ⟨⟨(q.advance hb p.1 fr ax).1,p.2.trans (template_caller hb.1 fr)⟩,(q.advance hb p.1 fr ax).2⟩

def OutcomeT (m₀ : Ram) (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (t : Nat) (regs : Regs) (start k : Nat) (z : PlatformState) : Prop :=
  Failed w e sig b t regs k z ∨
  ∃ i x r, Cursor w e sig b t regs start 10 i x ∧ Queue.PostedRss w e sig b r i x k z ∧
    Span e sig (PC.protect (NicExec.AdminCheck w e sig)) i x k z ∧ r[5] = 0x123ffd0 ∧
    Frame (Window 0x62a9c0 22) m₀ x.cpu.external

theorem Returned.postT (out : Returned w e sig 0x123fde8 0x123fe30 0x123fdf0 0x20a044 9 i x j y)
    (hb : Booted pin w e b) (cur : CursorT m₀ w e sig b t regs start 9 i x)
    (call : Queue.RssCall w e sig b r k z i x)
    (bp : r[5] = 0x123ffd0) (base : r[14] = 0xa8000040) :
    Resume.Plan e sig (Assembly.Tick w e sig b) j y (OutcomeT m₀ w e sig b t regs start) := by
  have fr := out.frame (.inr (.inl rfl)) (by decide) (by decide)
  by_cases ax : y.cpu.GPR[0].setWidth 32 = 0
  · have stop := Queue.returnFailure (call.failed (i := j) hb.2.1 out.call.ready
      out.call.pc out.call.sp out.stack ax)
    apply (stop.plan.map (Q := Assembly.Tick w e sig b)
      (fun _ _ _ _ _ u => .nicGuarded u.1)).weaken
    rintro l d ⟨span,_,done,down⟩
    exact Or.inl (out.failure hb cur.1 fr span down.ready
      ((down.regs 4 (by decide) (by decide)).trans done.sp) down.pc)
  obtain ⟨next,_⟩ := out.advance hb cur.1 fr ax
  have pre := next.caller
  have prep := pre.rx.prepare pre.zero next.pre.layout.rx
    ⟨next.pre.layout.live,next.pre.layout.rss rfl⟩ next.pre.idle next.pre.layout.txProgrammed
  have plan := call.post hb.2.1 hb out.call.ready out.call.pc out.call.sp out.stack ax base
    pre.counters prep pre.events pre.tx pre.mac
  apply (plan.history.plan.map (Q := Assembly.Tick w e sig b)
    (fun _ _ _ _ _ u => .nicAdmin u.1)).weaken
  rintro l d ⟨path,_,post⟩
  exact Or.inr ⟨j,y,r,next,post,path,bp,cur.2.trans (template_caller hb.1 fr)⟩

theorem CursorT.finish (p : CursorT m₀ w e sig b t regs start 9 i x) (hb : Booted pin w e b)
    (entry : Queue.RssEntered w e sig b t regs r i x j y)
    (bp : r[5] = 0x123ffd0) (base : r[14] = 0xa8000040) :
    Resume.Plan e sig (Assembly.Tick w e sig b) j y (OutcomeT m₀ w e sig b t regs start) := by
  have pos := p.rss hb entry
  obtain ⟨_,_,_,_,_,rss⟩ := entry.caller.entry
  obtain ⟨_,_,args,_⟩ := rss.entry
  have ready : Ready 9 y := ⟨by decide,by decide,pos.1.pre,by intro; omega,fun _ => rss.zero,
    pos.1.marks,pos.1.caller.events,pos.1.caller.admin,pos.1.caller.aenq⟩
  have run := ready.run (sig := sig) (i := j) hb.2.1 entry.command args.rsi (by decide)
    args.cx pos.1.caller.report.session.nonzero (by decide)
  refine (run.map (Q := Assembly.Tick w e sig b) (fun _ _ _ _ _ u => .nicRead u.1)).bind ?_
  intro l d out
  exact out.postT hb pos entry.caller bp base

theorem Entered.runT (p : Entered w e sig b t regs start h ret i x)
    (tf : Frame (Window 0x62a9c0 22) m₀ x.cpu.external)
    (hb : Booted pin w e b) (lo : 5 ≤ h) (hi : h < 9)
    (known : ret = 0x208f91 ∨ ret = 0x209028 ∨ ret = 0x20909d ∨ ret = 0x209134) :
    Resume.Plan e sig (Assembly.Tick w e sig b) i x (fun j y =>
      Failed w e sig b t regs j y ∨ (Completed w e sig b t regs start h i x j y ∧
        Frame (Window 0x62a9c0 22) m₀ y.cpu.external)) := by
  have cur := p.cursor
  have ready : Ready h x := ⟨by omega,by omega,cur.pre,by intro; omega,by intro; omega,
    cur.marks,cur.caller.events,cur.caller.admin,cur.caller.aenq⟩
  obtain ⟨_,entry,_,_⟩ := p.cmd.entry
  have run := ready.run (sig := sig) (i := i) hb.2.1 p.cmd.call entry.rsi (by decide)
    entry.cx cur.caller.report.session.nonzero (by decide)
  refine (run.map (Q := Assembly.Tick w e sig b) (fun _ _ _ _ _ u => .nicRead u.1)).bind ?_
  intro j y q
  have fr := q.frame (.inr (.inl rfl)) (by decide) (by decide)
  by_cases ax : y.cpu.GPR[0].setWidth 32 = 0
  · obtain ⟨⟨_,resume,_,_⟩,_⟩ := p.cmd.returned q.call
    have stop := Queue.returnFailure (Queue.failureJoinString (sig := sig) (i := j)
      hb.2.1 resume ax known)
    apply (stop.plan.map (Q := Assembly.Tick w e sig b) (fun _ _ _ _ _ u => .nicGuarded u.1)).weaken
    rintro k z ⟨span,_,retired,down⟩
    exact Or.inl (q.failure hb cur fr span down.ready
      ((down.regs 4 (by decide) (by decide)).trans retired.sp) down.pc)
  obtain ⟨next,data⟩ := q.advance hb cur fr ax
  exact .here (.inr ⟨⟨next,q.call,ax,data⟩,tf.trans (template_caller hb.1 fr)⟩)

theorem Entered.txCqT (p : Entered w e sig b t regs start 5 0x208f91 i x)
    (tf : Frame (Window 0x62a9c0 22) m₀ x.cpu.external) (hb : Booted pin w e b) :
    Resume.Plan e sig (Assembly.Tick w e sig b) i x (fun j y =>
      Failed w e sig b t regs j y ∨ (Entered w e sig b t regs start 6 0x209028 j y ∧
        Frame (Window 0x62a9c0 22) m₀ y.cpu.external)) := by
  refine (p.runT tf hb (by decide) (by decide) (.inl rfl)).bind ?_
  rintro j y (down | ⟨q,tq⟩)
  · exact .here (.inl down)
  have next := p.cmd.afterTxCq q.back hb q.cursor.caller q.ax q.reply
  exact next.plan.weaken fun call =>
    .inr ⟨⟨q.cursor.queue hb call.caller call.current.ready,call.command⟩,
      tq.trans (template_callerKept hb.1 call.caller.frame)⟩

theorem Entered.txSqT (p : Entered w e sig b t regs start 6 0x209028 i x)
    (tf : Frame (Window 0x62a9c0 22) m₀ x.cpu.external) (hb : Booted pin w e b) :
    Resume.Plan e sig (Assembly.Tick w e sig b) i x (fun j y =>
      Failed w e sig b t regs j y ∨ (Entered w e sig b t regs start 7 0x20909d j y ∧
        Frame (Window 0x62a9c0 22) m₀ y.cpu.external)) := by
  refine (p.runT tf hb (by decide) (by decide) (.inr (.inl rfl))).bind ?_
  rintro j y (down | ⟨q,tq⟩)
  · exact .here (.inl down)
  have next := p.cmd.afterTxSq q.back hb q.cursor.caller q.ax q.reply
  exact next.plan.weaken fun call =>
    .inr ⟨⟨q.cursor.queue hb call.caller call.current.ready,call.command⟩,
      tq.trans (template_callerKept hb.1 call.caller.frame)⟩

theorem Entered.rxCqT (p : Entered w e sig b t regs start 7 0x20909d i x)
    (tf : Frame (Window 0x62a9c0 22) m₀ x.cpu.external) (hb : Booted pin w e b) :
    Resume.Plan e sig (Assembly.Tick w e sig b) i x (fun j y =>
      Failed w e sig b t regs j y ∨ (Entered w e sig b t regs start 8 0x209134 j y ∧
        Frame (Window 0x62a9c0 22) m₀ y.cpu.external)) := by
  refine (p.runT tf hb (by decide) (by decide) (.inr (.inr (.inl rfl)))).bind ?_
  rintro j y (down | ⟨q,tq⟩)
  · exact .here (.inl down)
  have next := p.cmd.afterRxCq q.back hb q.cursor.caller q.ax q.reply
  exact next.plan.weaken fun call =>
    .inr ⟨⟨q.cursor.queue hb call.caller call.current.ready,call.command⟩,
      tq.trans (template_callerKept hb.1 call.caller.frame)⟩

theorem Entered.rxSqT (p : Entered w e sig b t regs start 8 0x209134 i x)
    (tf : Frame (Window 0x62a9c0 22) m₀ x.cpu.external) (hb : Booted pin w e b) :
    Resume.Plan e sig (Assembly.Tick w e sig b) i x (OutcomeT m₀ w e sig b t regs start) := by
  refine (p.runT tf hb (by decide) (by decide) (.inr (.inr (.inr rfl)))).bind ?_
  rintro j y (down | ⟨q,tq⟩)
  · exact .here (.inl down)
  obtain ⟨⟨prior,back,bp,base⟩,copy⟩ := p.cmd.returned q.back
  have next := Queue.rssCommand (m := y.cpu.external) hb q.cursor.caller back q.ax q.reply (copy q.ax)
  exact next.plan.bind fun entry => CursorT.finish ⟨q.cursor,tq⟩ hb entry bp base

theorem Start.getT (s : Start w e sig b t regs r i x) (hb : Booted pin w e b)
    (pre : RunGuardCold.AdminPrefix w e sig b i x) (tables : UserRun.TableFrame b x) :
    Resume.Plan e sig (Assembly.Tick w e sig b) i x (fun k z =>
      FeatureReply w e sig b t regs r i 2 0x123fde0 0x123fd60 0x209b05 k z ∧
        Frame (Window 0x62a9c0 22) x.cpu.external z.cpu.external) := by
  apply ((s.run hb).map (Q := Assembly.Tick w e sig b)
    (fun _ _ _ _ _ u => .nicRead u.1)).weaken
  rintro k z ⟨j,y,req,out⟩
  have pos := (s.cursor pre tables).feature hb req.sent.toSpanAt
  refine ⟨out.feature pos (by decide) (by decide) req.sent.bp (req.sent.base.trans s.r12)
    (by intro; omega) req.sent.saved (attrByte.equal (attrByte.span hb.1 req.sent.frame) s.equal),?_⟩
  exact (template_kept hb.1 req.sent.frame).trans
    (template_caller hb.1 (out.frame (.inl rfl) (by decide) (by decide)))

theorem FeatureReply.setT (out : FeatureReply w e sig b t regs r start 2
    0x123fde0 0x123fd60 0x209b05 j y) (tf : Frame (Window 0x62a9c0 22) m₀ y.cpu.external)
    (hb : Booted pin w e b) :
    Resume.Plan e sig (Assembly.Tick w e sig b) j y (fun k z =>
      Failed w e sig b t regs k z ∨
      (FeatureReply w e sig b t regs r start 3 0x123fe20 0x123fda0 0x209b96 k z ∧
        Frame (Window 0x62a9c0 22) m₀ z.cpu.external)) := by
  obtain ⟨i,x,cur,q,fr⟩ := out.cut
  have test := Features.afterGet (i := j) (sig := sig) hb.2.1 q.call.ready
    q.call.pc q.call.sp out.bp out.saved
  refine (test.plan.map (Q := Assembly.Tick w e sig b)
    (fun _ _ _ _ _ u => .nicGuarded u.1)).bind ?_
  intro k z branch
  by_cases ax : y.cpu.GPR[0].setWidth 32 = 0
  · have zero : (view y).regs[0].setWidth 32 = 0 := ax
    rw [Queue.resultPC,ite_eq_left zero] at branch
    exact (q.reject hb cur fr branch).weaken fun done => Or.inl done
  have nz : (view y).regs[0].setWidth 32 ≠ 0 := ax
  rw [Queue.resultPC,ite_eq_right nz] at branch
  obtain ⟨next,data⟩ := q.advance hb cur fr ax
  have send := branch.submitSet hb.2.1 q.call.tail data (q.call.ok ax).2
  refine (send.plan.map (Q := Assembly.Tick w e sig b)
    (fun _ _ _ _ _ u => .nicGuarded u.1)).bind ?_
  rintro l a ⟨m,d,mask,sent⟩
  have posT := ((CursorT.feature (m₀ := m₀) ⟨next,tf⟩ hb branch.toSpanAt).feature hb
    mask.toSpanAt).feature hb sent.toSpanAt
  have pos := posT.1
  have ready : Ready 3 a := ⟨by decide,by decide,pos.pre,by intro; omega,by intro; omega,
    pos.marks,pos.caller.events,pos.caller.admin,pos.caller.aenq⟩
  have run := ready.run (i := l) (sig := sig) (sp := 0x123fd58) (ptr := 0x123fe20)
    (ret := 0x209b96) (dst := 0x123fda0) hb.2.1 sent.call sent.si (by decide) sent.cx
    pos.caller.report.session.nonzero (by decide)
  apply (run.map (Q := Assembly.Tick w e sig b) (fun _ _ _ _ _ u => .nicRead u.1)).weaken
  intro n v ret
  have kept := branch.frame.trans (mask.frame.trans sent.frame)
  exact Or.inr ⟨ret.feature pos (by decide) (by decide) sent.bp
    (sent.base.trans (mask.base.trans (branch.base.trans out.base)))
    (fun _ => sent.r14.trans mask.zero) sent.saved (attrByte.equal (attrByte.span hb.1 kept) out.equal),
    posT.2.trans (template_caller hb.1 (ret.frame (.inl rfl) (by decide) (by decide)))⟩

theorem FeatureReply.mtuT (out : FeatureReply w e sig b t regs r start 3
    0x123fe20 0x123fda0 0x209b96 j y) (tf : Frame (Window 0x62a9c0 22) m₀ y.cpu.external)
    (hb : Booted pin w e b) :
    Resume.Plan e sig (Assembly.Tick w e sig b) j y (fun k z =>
      Failed w e sig b t regs k z ∨
      (FeatureReply w e sig b t regs r start 4 0x123fe20 0x123fda0 0x209c16 k z ∧
        Frame (Window 0x62a9c0 22) m₀ z.cpu.external)) := by
  obtain ⟨i,x,cur,q,fr⟩ := out.cut
  have test := Features.afterSet (i := j) (sig := sig) hb.2.1 q.call.ready
    q.call.pc q.call.sp out.bp out.saved (out.zero rfl)
  refine (test.plan.map (Q := Assembly.Tick w e sig b)
    (fun _ _ _ _ _ u => .nicGuarded u.1)).bind ?_
  intro k z branch
  by_cases ax : y.cpu.GPR[0].setWidth 32 = 0
  · have zero : (view y).regs[0].setWidth 32 = 0 := ax
    rw [Queue.resultPC,ite_eq_left zero] at branch
    exact (q.reject hb cur fr branch).weaken fun done => Or.inl done
  have nz : (view y).regs[0].setWidth 32 ≠ 0 := ax
  rw [Queue.resultPC,ite_eq_right nz] at branch
  obtain ⟨next,_⟩ := q.advance hb cur fr ax
  have midT := CursorT.feature (m₀ := m₀) ⟨next,tf⟩ hb branch.toSpanAt
  have mid := midT.1
  have send := branch.submitMtu hb.2.1 out.base q.call.tail mid.caller.events
    mid.pre.layout.live (mid.pre.layout.groups (by decide))
  refine (send.plan.map (Q := Assembly.Tick w e sig b)
    (fun _ _ _ _ _ u => .nicRead u.1)).bind ?_
  rintro l a ⟨m,d,paid,sent⟩
  obtain ⟨afterT,credits⟩ := midT.paid hb paid
  have after := afterT.1
  have posT := afterT.feature hb sent.toSpanAt
  have pos := posT.1
  have last := sent.toSpanAt.advance hb after.caller after.marks
  have ready : Ready 4 a := ⟨by decide,by decide,pos.pre,fun _ => last.2.2.2.2.trans credits,
    by intro; omega,pos.marks,pos.caller.events,pos.caller.admin,pos.caller.aenq⟩
  have run := ready.run (i := l) (sig := sig) (sp := 0x123fd58) (ptr := 0x123fe20)
    (ret := 0x209c16) (dst := 0x123fda0) hb.2.1 sent.call sent.si (by decide) sent.cx
    pos.caller.report.session.nonzero (by decide)
  apply (run.map (Q := Assembly.Tick w e sig b) (fun _ _ _ _ _ u => .nicRead u.1)).weaken
  intro n v ret
  have kept := (attrByte.span hb.1 branch.frame).trans
    ((paid.frame.mono fun _ hp => attrByte.protected hb.1 hp).trans (attrByte.span hb.1 sent.frame))
  have base : d.cpu.GPR[12] = 0xb2d05e00 := by
    rw [paid.credit.result.regs,branch.base,out.base]
  exact Or.inr ⟨ret.feature pos (by decide) (by decide) sent.bp
    (sent.base.trans base)
    (by intro; omega) sent.saved (attrByte.equal kept out.equal),
    posT.2.trans (template_caller hb.1 (ret.frame (.inl rfl) (by decide) (by decide)))⟩

theorem FeatureReply.firstT (out : FeatureReply w e sig b t regs r start 4
    0x123fe20 0x123fda0 0x209c16 j y) (tf : Frame (Window 0x62a9c0 22) m₀ y.cpu.external)
    (hb : Booted pin w e b)
    (outer : r[5] = 0x123ffd0) (bar : r[14] = 0xa8000040) :
    Resume.Plan e sig (Assembly.Tick w e sig b) j y (fun k z =>
      Failed w e sig b t regs k z ∨ (Entered w e sig b t regs start 5 0x208f91 k z ∧
        Frame (Window 0x62a9c0 22) m₀ z.cpu.external)) := by
  obtain ⟨i,x,cur,q,fr⟩ := out.cut
  have restore := AttrReturn.mtuReturn (i := j) (sig := sig) hb.2.1 q.call.ready
    q.call.pc q.call.sp out.saved
  refine (restore.plan.map (Q := Assembly.Tick w e sig b)
    (fun _ _ _ _ _ u => .nicGuarded u.1)).bind ?_
  intro k z done
  have eq := attrByte.equal (done.frame.mono fun _ hp => (attrByte.protected hb.1 hp).1) out.equal
  obtain ⟨_,_,route⟩ := Attributes.enterQueues (sig := sig) (b := b) (i := k) hb.2.1 done.ready
    done.pc done.sp (done.bp.trans outer) (fun _ => eq)
  apply route.plan.weaken
  rintro l d ⟨_,span,path⟩
  have both : Queue.CallerSpan w e sig j y l d :=
    ⟨done.strings.trans span.fields,done.path.trans span.path,
      (done.frame.mono fun _ hp => hp.1).trans span.frame⟩
  by_cases fail : d.cpu.RIP = 0x208ed0
  · have sp : d.cpu.GPR[4] = 0x123fe90 := by
      rcases path with ⟨rejected,_⟩ | ⟨_,_,_,_,call⟩
      · exact rejected.sp
      · obtain ⟨_,_,entry⟩ := call.entry
        have bad := entry.pc.symm.trans fail
        exact False.elim ((by decide : (0x209d70 : Addr) ≠ 0x208ed0) bad)
    exact Or.inl (q.failure hb cur fr both path.ready sp fail)
  obtain ⟨ok,a,entry,bp,base⟩ := path.call fail
  have ax : y.cpu.GPR[0].setWidth 32 ≠ 0 := by
    intro zero
    apply ok
    rw [done.result,zero]
    rfl
  obtain ⟨next,_⟩ := q.advance hb cur fr ax
  have cmd := both.command hb.1 q.call.tail (by decide) entry bp
  rw [base,done.base,bar] at cmd
  have nextT := CursorT.queue (m₀ := m₀) ⟨next,tf⟩ hb both path.ready
  exact Or.inr ⟨⟨nextT.1,cmd⟩,nextT.2⟩

theorem Start.queuesT (s : Start w e sig b t regs r i x) (hb : Booted pin w e b)
    (pre : RunGuardCold.AdminPrefix w e sig b i x) (tables : UserRun.TableFrame b x) :
    Resume.Plan e sig (Assembly.Tick w e sig b) i x (fun k z =>
      Failed w e sig b t regs k z ∨ (Entered w e sig b t regs i 5 0x208f91 k z ∧
        Frame (Window 0x62a9c0 22) x.cpu.external z.cpu.external)) := by
  refine (s.getT hb pre tables).bind ?_
  rintro j y ⟨first,f1⟩
  refine (first.setT f1 hb).bind ?_
  rintro k z (failed | ⟨second,f2⟩)
  · exact .here (.inl failed)
  refine (second.mtuT f2 hb).bind ?_
  rintro l d (failed | ⟨third,f3⟩)
  · exact .here (.inl failed)
  exact third.firstT f3 hb s.outer s.bar

theorem Start.commandsT (s : Start w e sig b t regs r i x) (hb : Booted pin w e b)
    (pre : RunGuardCold.AdminPrefix w e sig b i x) (tables : UserRun.TableFrame b x) :
    Resume.Plan e sig (Assembly.Tick w e sig b) i x
      (OutcomeT x.cpu.external w e sig b t regs i) := by
  refine (s.queuesT hb pre tables).bind ?_
  rintro j y (down | ⟨txCq,f1⟩)
  · exact .here (.inl down)
  refine (txCq.txCqT f1 hb).bind ?_
  rintro k z (down | ⟨txSq,f2⟩)
  · exact .here (.inl down)
  refine (txSq.txSqT f2 hb).bind ?_
  rintro l d (down | ⟨rxCq,f3⟩)
  · exact .here (.inl down)
  refine (rxCq.rxCqT f3 hb).bind ?_
  rintro a v (down | ⟨rxSq,f4⟩)
  · exact .here (.inl down)
  exact rxSq.rxSqT f4 hb

end Kernel.Proofs.Direct.NicExec.Admin
