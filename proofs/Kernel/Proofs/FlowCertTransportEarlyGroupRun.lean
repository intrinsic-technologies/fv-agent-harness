import Kernel.Proofs.FlowCertTransportEarlyCredit
import Kernel.Proofs.NicExecCommandMtu
import Kernel.Proofs.FlowCertTransportEarlyCommand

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

theorem enterGroupsKept (p : NicExec.Admin.Start w e sig b t regs r i x) (hb : Booted pin w e b) :
    Resume.PlanCost e sig (Kept (Guarded w e sig)) 15 i x (Get w e sig b t regs r i x) := by
  apply (getGroupsKept (sig := sig) (i := i) hb.2.1 p.caller.ready
    p.pc p.sp p.bp p.saved p.caller.tail).weaken
  intro j y sent
  obtain ⟨caller,marks,_,events,_⟩ := sent.toSpanAt.advance hb p.caller p.marks
  have held := p.between.through p.caller.events.dma sent.path fun q => q.1.1.tracked.quiet.2.2
  have ready : NicExec.Admin.Ready 2 y :=
    ⟨by decide,by decide,held,by intro; omega,by intro; omega,marks,
      caller.events,caller.admin,caller.aenq⟩
  have freq : NanoTime.mhz y.cpu.external = NanoTime.mhz x.cpu.external := by
    apply sent.frame.load
    refine ⟨by decide,by decide,fun a lo hi => ?_⟩
    refine ⟨Inputs.stable hb.1 (NanoTime.mhz_input.2.2 a lo hi),?_⟩
    simp only [BitVec.reduceToNat] at lo hi
    unfold Window
    omega
  exact ⟨sent,caller,events,ready,by rw [freq]; exact p.frequency⟩

theorem runGroupsKept (p : NicExec.Admin.Start w e sig b t regs r i x) (hb : Booted pin w e b) :
    Resume.Plan e sig (Kept (NicAdmin.ReadCheck w e sig)) i x (fun k z =>
      ∃ j y, Get w e sig b t regs r i x j y ∧
        NicExec.Admin.Returned w e sig 0x123fd58 0x123fde0 0x123fd60 0x209b05 2 j y k z) := by
  refine ((enterGroupsKept p hb).plan.map (Q := Kept (NicAdmin.ReadCheck w e sig))
    (fun _ _ _ _ _ q => q.relabel (.inl q.logged.1))).bind ?_
  intro j y req
  have run := commandRunKept (sig := sig) (i := j) (sp := 0x123fd58) (ptr := 0x123fde0)
    (ret := 0x209b05) (dst := 0x123fd60) req.ready hb.2.1 req.sent.call req.sent.si
    (by decide) req.sent.cx req.freq (by decide)
  exact run.weaken fun reply => ⟨j,y,req,reply⟩

theorem commandRejectKept (q : NicExec.Admin.Returned w e sig sp ptr dst ret h i x j y)
    (hb : Booted pin w e b) (p : NicExec.Admin.Cursor w e sig b t regs start h i x)
    (fr : Frame (CallerByte w) x.cpu.external y.cpu.external)
    (test : Features.Tested w e sig r 0x209c19 j y k z) :
    Resume.Plan e sig (Kept (Assembly.Tick w e sig b)) k z (Failed w e sig b t regs) := by
  apply ((rejectFeatureKept test hb.2.1).plan.map (Q := Kept (Assembly.Tick w e sig b))
    (fun _ _ _ _ _ u => u.relabel (.nicGuarded u.logged.1))).weaken
  intro l d down
  exact q.failure hb p fr ⟨test.strings.trans down.fields,test.path.trans down.path,
    (test.stable.trans down.frame).mono fun _ hp => hp.1⟩ down.ready down.sp down.pc

theorem getKept (s : NicExec.Admin.Start w e sig b t regs r i x) (hb : Booted pin w e b)
    (pre : RunGuardCold.AdminPrefix w e sig b i x) (tables : UserRun.TableFrame b x) :
    Resume.Plan e sig (Kept (Assembly.Tick w e sig b)) i x
      (FeatureReply w e sig b t regs r i 2 0x123fde0 0x123fd60 0x209b05) := by
  apply ((runGroupsKept s hb).map (Q := Kept (Assembly.Tick w e sig b))
    (fun _ _ _ _ _ u => u.relabel (.nicRead u.logged.1))).weaken
  rintro k z ⟨j,y,req,out⟩
  have pos := (s.cursor pre tables).feature hb req.sent.toSpanAt
  exact out.feature pos (by decide) (by decide) req.sent.bp (req.sent.base.trans s.r12)
    (by intro; omega) req.sent.saved (attrByte.equal (attrByte.span hb.1 req.sent.frame) s.equal)

theorem setKept (out : FeatureReply w e sig b t regs r start 2
    0x123fde0 0x123fd60 0x209b05 j y) (hb : Booted pin w e b) :
    Resume.Plan e sig (Kept (Assembly.Tick w e sig b)) j y (fun k z =>
      Failed w e sig b t regs k z ∨
      FeatureReply w e sig b t regs r start 3 0x123fe20 0x123fda0 0x209b96 k z) := by
  obtain ⟨i,x,cur,q,fr⟩ := out.cut
  have test := afterGetKept (i := j) (sig := sig) hb.2.1 q.call.ready
    q.call.pc q.call.sp out.bp out.saved
  refine (test.plan.map (Q := Kept (Assembly.Tick w e sig b))
    (fun _ _ _ _ _ u => u.relabel (.nicGuarded u.logged.1))).bind ?_
  intro k z branch
  by_cases ax : y.cpu.GPR[0].setWidth 32 = 0
  · have zero : (view y).regs[0].setWidth 32 = 0 := ax
    rw [Queue.resultPC,ite_eq_left zero] at branch
    exact (commandRejectKept q hb cur fr branch).weaken fun done => Or.inl done
  have nz : (view y).regs[0].setWidth 32 ≠ 0 := ax
  rw [Queue.resultPC,ite_eq_right nz] at branch
  obtain ⟨next,data⟩ := q.advance hb cur fr ax
  have send := submitSetKept branch hb.2.1 q.call.tail data (q.call.ok ax).2
  refine (send.plan.map (Q := Kept (Assembly.Tick w e sig b))
    (fun _ _ _ _ _ u => u.relabel (.nicGuarded u.logged.1))).bind ?_
  rintro l a ⟨m,d,mask,sent⟩
  have pos := ((next.feature hb branch.toSpanAt).feature hb mask.toSpanAt).feature hb sent.toSpanAt
  have ready : NicExec.Admin.Ready 3 a := ⟨by decide,by decide,pos.pre,by intro; omega,by intro; omega,
    pos.marks,pos.caller.events,pos.caller.admin,pos.caller.aenq⟩
  have run := commandRunKept (i := l) (sig := sig) (sp := 0x123fd58) (ptr := 0x123fe20)
    (ret := 0x209b96) (dst := 0x123fda0) ready hb.2.1 sent.call sent.si (by decide) sent.cx
    pos.caller.report.session.nonzero (by decide)
  apply (run.map (Q := Kept (Assembly.Tick w e sig b)) (fun _ _ _ _ _ u => u.relabel (.nicRead u.logged.1))).weaken
  intro n v ret
  have kept := branch.frame.trans (mask.frame.trans sent.frame)
  exact Or.inr (ret.feature pos (by decide) (by decide) sent.bp
    (sent.base.trans (mask.base.trans (branch.base.trans out.base)))
    (fun _ => sent.r14.trans mask.zero) sent.saved (attrByte.equal (attrByte.span hb.1 kept) out.equal))

theorem mtuKept (out : FeatureReply w e sig b t regs r start 3
    0x123fe20 0x123fda0 0x209b96 j y) (hb : Booted pin w e b) :
    Resume.Plan e sig (Kept (Assembly.Tick w e sig b)) j y (fun k z =>
      Failed w e sig b t regs k z ∨
      FeatureReply w e sig b t regs r start 4 0x123fe20 0x123fda0 0x209c16 k z) := by
  obtain ⟨i,x,cur,q,fr⟩ := out.cut
  have test := afterSetKept (i := j) (sig := sig) hb.2.1 q.call.ready
    q.call.pc q.call.sp out.bp out.saved (out.zero rfl)
  refine (test.plan.map (Q := Kept (Assembly.Tick w e sig b))
    (fun _ _ _ _ _ u => u.relabel (.nicGuarded u.logged.1))).bind ?_
  intro k z branch
  by_cases ax : y.cpu.GPR[0].setWidth 32 = 0
  · have zero : (view y).regs[0].setWidth 32 = 0 := ax
    rw [Queue.resultPC,ite_eq_left zero] at branch
    exact (commandRejectKept q hb cur fr branch).weaken fun done => Or.inl done
  have nz : (view y).regs[0].setWidth 32 ≠ 0 := ax
  rw [Queue.resultPC,ite_eq_right nz] at branch
  obtain ⟨next,_⟩ := q.advance hb cur fr ax
  have mid := next.feature hb branch.toSpanAt
  have send := submitMtuKept branch hb.2.1 out.base q.call.tail mid.caller.events
    mid.pre.layout.live (mid.pre.layout.groups (by decide))
  refine (send.plan.map (Q := Kept (Assembly.Tick w e sig b))
    (fun _ _ _ _ _ u => u.relabel (.nicRead u.logged.1))).bind ?_
  rintro l a ⟨m,d,paid,sent⟩
  obtain ⟨after,credits⟩ := mid.paid hb paid
  have pos := after.feature hb sent.toSpanAt
  have last := sent.toSpanAt.advance hb after.caller after.marks
  have ready : NicExec.Admin.Ready 4 a := ⟨by decide,by decide,pos.pre,fun _ => last.2.2.2.2.trans credits,
    by intro; omega,pos.marks,pos.caller.events,pos.caller.admin,pos.caller.aenq⟩
  have run := commandRunKept (i := l) (sig := sig) (sp := 0x123fd58) (ptr := 0x123fe20)
    (ret := 0x209c16) (dst := 0x123fda0) ready hb.2.1 sent.call sent.si (by decide) sent.cx
    pos.caller.report.session.nonzero (by decide)
  apply (run.map (Q := Kept (Assembly.Tick w e sig b)) (fun _ _ _ _ _ u => u.relabel (.nicRead u.logged.1))).weaken
  intro n v ret
  have kept := (attrByte.span hb.1 branch.frame).trans
    ((paid.frame.mono fun _ hp => attrByte.protected hb.1 hp).trans (attrByte.span hb.1 sent.frame))
  have base : d.cpu.GPR[12] = 0xb2d05e00 := by
    rw [paid.credit.result.regs,branch.base,out.base]
  exact Or.inr (ret.feature pos (by decide) (by decide) sent.bp
    (sent.base.trans base)
    (by intro; omega) sent.saved (attrByte.equal kept out.equal))

end Kernel.Proofs.Direct.NetRun.Early
