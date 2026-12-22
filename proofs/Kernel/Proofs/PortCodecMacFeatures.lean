import Kernel.Proofs.PortCodecMacOrdinary
import Kernel.Proofs.NicExecCommandFirst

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

omit [Kernel.Proofs.NetworkConfig] in
theorem featureFixed {m n : Ram} (fr : Frame (Features.Kept w) m n) :
    Frame (nicFixed w) m n := by
  apply fr.mono
  rintro a ⟨stable,_,stack,words⟩
  refine ⟨stable,?_⟩
  unfold Window at stack words ⊢
  omega

theorem Returned.rejectLogged (q : Returned w e sig sp ptr dst ret h i x j y)
    (hb : Booted pin w e b) (p : Cursor w e sig b t regs start h i x)
    (fr : Frame (CallerByte w) x.cpu.external y.cpu.external)
    (test : Features.Tested w e sig r 0x209c19 j y k z)
    (acc : Frame (nicFixed w) root y.cpu.external) :
    Resume.Plan e sig (CommandStep w e sig) k z (fun l d =>
      Frame (nicFixed w) root d.cpu.external ∧ Failed w e sig b t regs l d) := by
  apply ((test.reject hb.2.1).plan.map (Q := CommandStep w e sig)
    (fun _ _ _ _ _ u => .guarded u)).weaken
  intro l d down
  have both : Queue.CallerSpan w e sig j y l d :=
    ⟨test.strings.trans down.fields,test.path.trans down.path,
      (test.stable.trans down.frame).mono fun _ hp => hp.1⟩
  exact ⟨acc.trans both.fixed,q.failure hb p fr both down.ready down.sp down.pc⟩

theorem Start.getLogged (s : Start w e sig b t regs r i x) (hb : Booted pin w e b)
    (pre : RunGuardCold.AdminPrefix w e sig b i x) (tables : UserRun.TableFrame b x) :
    Resume.Plan e sig (CommandStep w e sig) i x (fun k z =>
      Frame (nicFixed w) x.cpu.external z.cpu.external ∧
      FeatureReply w e sig b t regs r i 2 0x123fde0 0x123fd60 0x209b05 k z) := by
  refine ((s.enter hb).plan.map (Q := CommandStep w e sig)
    (fun _ _ _ _ _ u => .guarded u)).bind ?_
  intro j y req
  have run := req.ready.runOrdinary (sig := sig) (i := j) (sp := 0x123fd58) (ptr := 0x123fde0)
    (ret := 0x209b05) (dst := 0x123fd60) hb.2.1 req.sent.call req.sent.si
    (by decide) req.sent.cx req.freq (by decide)
  apply run.weaken
  intro k z out
  have fr := out.frame (.inl rfl) (by decide) (by decide)
  refine ⟨(featureFixed req.sent.frame).trans (fixed fr),?_⟩
  have pos := (s.cursor pre tables).feature hb req.sent.toSpanAt
  exact out.feature pos (by decide) (by decide) req.sent.bp (req.sent.base.trans s.r12)
    (by intro; omega) req.sent.saved (attrByte.equal (attrByte.span hb.1 req.sent.frame) s.equal)

theorem FeatureReply.setLogged (out : FeatureReply w e sig b t regs r start 2
    0x123fde0 0x123fd60 0x209b05 j y) (hb : Booted pin w e b)
    (acc : Frame (nicFixed w) root y.cpu.external) :
    Resume.Plan e sig (CommandStep w e sig) j y (fun k z =>
      Frame (nicFixed w) root z.cpu.external ∧
      (Failed w e sig b t regs k z ∨
        FeatureReply w e sig b t regs r start 3 0x123fe20 0x123fda0 0x209b96 k z)) := by
  obtain ⟨i,x,cur,q,fr⟩ := out.cut
  have test := Features.afterGet (i := j) (sig := sig) hb.2.1 q.call.ready
    q.call.pc q.call.sp out.bp out.saved
  refine (test.plan.map (Q := CommandStep w e sig)
    (fun _ _ _ _ _ u => .guarded u)).bind ?_
  intro k z branch
  by_cases ax : y.cpu.GPR[0].setWidth 32 = 0
  · have zero : (view y).regs[0].setWidth 32 = 0 := ax
    rw [Queue.resultPC,ite_eq_left zero] at branch
    exact (q.rejectLogged hb cur fr branch acc).weaken fun done => ⟨done.1,.inl done.2⟩
  have nz : (view y).regs[0].setWidth 32 ≠ 0 := ax
  rw [Queue.resultPC,ite_eq_right nz] at branch
  obtain ⟨next,data⟩ := q.advance hb cur fr ax
  have send := branch.submitSet hb.2.1 q.call.tail data (q.call.ok ax).2
  refine (send.plan.map (Q := CommandStep w e sig)
    (fun _ _ _ _ _ u => .guarded u)).bind ?_
  rintro l a ⟨m,d,mask,sent⟩
  have pos := ((next.feature hb branch.toSpanAt).feature hb mask.toSpanAt).feature hb sent.toSpanAt
  have ready : Ready 3 a := ⟨by decide,by decide,pos.pre,by intro; omega,by intro; omega,
    pos.marks,pos.caller.events,pos.caller.admin,pos.caller.aenq⟩
  have run := ready.runOrdinary (i := l) (sig := sig) (sp := 0x123fd58) (ptr := 0x123fe20)
    (ret := 0x209b96) (dst := 0x123fda0) hb.2.1 sent.call sent.si (by decide) sent.cx
    pos.caller.report.session.nonzero (by decide)
  apply run.weaken
  intro n v ret
  have kept := branch.frame.trans (mask.frame.trans sent.frame)
  have held := acc.trans (featureFixed kept)
  refine ⟨held.trans (fixed (ret.frame (.inl rfl) (by decide) (by decide))),?_⟩
  exact Or.inr (ret.feature pos (by decide) (by decide) sent.bp
    (sent.base.trans (mask.base.trans (branch.base.trans out.base)))
    (fun _ => sent.r14.trans mask.zero) sent.saved (attrByte.equal (attrByte.span hb.1 kept) out.equal))

theorem FeatureReply.mtuLogged (out : FeatureReply w e sig b t regs r start 3
    0x123fe20 0x123fda0 0x209b96 j y) (hb : Booted pin w e b)
    (acc : Frame (nicFixed w) root y.cpu.external) :
    Resume.Plan e sig (CommandStep w e sig) j y (fun k z =>
      Frame (nicFixed w) root z.cpu.external ∧
      (Failed w e sig b t regs k z ∨
        FeatureReply w e sig b t regs r start 4 0x123fe20 0x123fda0 0x209c16 k z)) := by
  obtain ⟨i,x,cur,q,fr⟩ := out.cut
  have test := Features.afterSet (i := j) (sig := sig) hb.2.1 q.call.ready
    q.call.pc q.call.sp out.bp out.saved (out.zero rfl)
  refine (test.plan.map (Q := CommandStep w e sig)
    (fun _ _ _ _ _ u => .guarded u)).bind ?_
  intro k z branch
  by_cases ax : y.cpu.GPR[0].setWidth 32 = 0
  · have zero : (view y).regs[0].setWidth 32 = 0 := ax
    rw [Queue.resultPC,ite_eq_left zero] at branch
    exact (q.rejectLogged hb cur fr branch acc).weaken fun done => ⟨done.1,.inl done.2⟩
  have nz : (view y).regs[0].setWidth 32 ≠ 0 := ax
  rw [Queue.resultPC,ite_eq_right nz] at branch
  obtain ⟨next,_⟩ := q.advance hb cur fr ax
  have mid := next.feature hb branch.toSpanAt
  have send := branch.submitMtuOrdinary hb.2.1 out.base q.call.tail mid.caller.events
    mid.pre.layout.live (mid.pre.layout.groups (by decide))
  refine send.plan.bind ?_
  rintro l a ⟨m,d,paid,sent⟩
  obtain ⟨after,credits⟩ := mid.paid hb paid
  have pos := after.feature hb sent.toSpanAt
  have last := sent.toSpanAt.advance hb after.caller after.marks
  have ready : Ready 4 a := ⟨by decide,by decide,pos.pre,fun _ => last.2.2.2.2.trans credits,
    by intro; omega,pos.marks,pos.caller.events,pos.caller.admin,pos.caller.aenq⟩
  have run := ready.runOrdinary (i := l) (sig := sig) (sp := 0x123fd58) (ptr := 0x123fe20)
    (ret := 0x209c16) (dst := 0x123fda0) hb.2.1 sent.call sent.si (by decide) sent.cx
    pos.caller.report.session.nonzero (by decide)
  apply run.weaken
  intro n v ret
  have kept := (attrByte.span hb.1 branch.frame).trans
    ((paid.frame.mono fun _ hp => attrByte.protected hb.1 hp).trans (attrByte.span hb.1 sent.frame))
  have base : d.cpu.GPR[12] = 0xb2d05e00 := by
    rw [paid.credit.result.regs,branch.base,out.base]
  have held := ((acc.trans (featureFixed branch.frame)).trans
    (paid.frame.mono fun _ hp => ⟨hp.1,hp.2.1⟩)).trans (featureFixed sent.frame)
  refine ⟨held.trans (fixed (ret.frame (.inl rfl) (by decide) (by decide))),?_⟩
  exact Or.inr (ret.feature pos (by decide) (by decide) sent.bp
    (sent.base.trans base)
    (by intro; omega) sent.saved (attrByte.equal kept out.equal))

theorem FeatureReply.firstLogged (out : FeatureReply w e sig b t regs r start 4
    0x123fe20 0x123fda0 0x209c16 j y) (hb : Booted pin w e b)
    (outer : r[5] = 0x123ffd0) (bar : r[14] = 0xa8000040)
    (acc : Frame (nicFixed w) root y.cpu.external) :
    Resume.Plan e sig (CommandStep w e sig) j y (fun k z =>
      Frame (nicFixed w) root z.cpu.external ∧
      (Failed w e sig b t regs k z ∨ Entered w e sig b t regs start 5 0x208f91 k z)) := by
  obtain ⟨i,x,cur,q,fr⟩ := out.cut
  have restore := AttrReturn.mtuReturn (i := j) (sig := sig) hb.2.1 q.call.ready
    q.call.pc q.call.sp out.saved
  refine (restore.plan.map (Q := CommandStep w e sig)
    (fun _ _ _ _ _ u => .guarded u)).bind ?_
  intro k z done
  have eq := attrByte.equal (done.frame.mono fun _ hp => (attrByte.protected hb.1 hp).1) out.equal
  obtain ⟨_,_,route⟩ := Attributes.queueRoute (sig := sig) (i := k) hb.2.1 done.ready
    done.pc done.sp (done.bp.trans outer) (fun _ => eq)
  apply (route.history.plan.map (Q := CommandStep w e sig)
    (fun _ _ _ _ _ u => .guarded u)).weaken
  rintro l d ⟨steps,_,fields,path⟩
  have span : Queue.CallerSpan w e sig k z l d := ⟨fields,steps,path.frame⟩
  have both : Queue.CallerSpan w e sig j y l d :=
    ⟨done.strings.trans span.fields,done.path.trans span.path,
      (done.frame.mono fun _ hp => hp.1).trans span.frame⟩
  refine ⟨acc.trans both.fixed,?_⟩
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
  exact Or.inr ⟨next.queue hb both path.ready,cmd⟩

theorem Start.queuesLogged (s : Start w e sig b t regs r i x) (hb : Booted pin w e b)
    (pre : RunGuardCold.AdminPrefix w e sig b i x) (tables : UserRun.TableFrame b x) :
    Resume.Plan e sig (CommandStep w e sig) i x (fun k z =>
      Frame (nicFixed w) x.cpu.external z.cpu.external ∧
      (Failed w e sig b t regs k z ∨ Entered w e sig b t regs i 5 0x208f91 k z)) := by
  refine (s.getLogged hb pre tables).bind ?_
  rintro j y ⟨held,first⟩
  refine (first.setLogged hb held).bind ?_
  rintro k z ⟨held,failed | second⟩
  · exact .here ⟨held,.inl failed⟩
  refine (second.mtuLogged hb held).bind ?_
  rintro l d ⟨held,failed | third⟩
  · exact .here ⟨held,.inl failed⟩
  exact third.firstLogged hb s.outer s.bar held

end Kernel.Proofs.Direct.NicExec.Admin
