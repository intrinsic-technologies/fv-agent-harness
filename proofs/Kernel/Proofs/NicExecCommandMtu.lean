import Kernel.Proofs.NicExecCommandGet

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

theorem FeatureReply.mtu (out : FeatureReply w e sig b t regs r start 3
    0x123fe20 0x123fda0 0x209b96 j y) (hb : Booted pin w e b) :
    Resume.Plan e sig (Assembly.Tick w e sig b) j y (fun k z =>
      Failed w e sig b t regs k z ∨
      FeatureReply w e sig b t regs r start 4 0x123fe20 0x123fda0 0x209c16 k z) := by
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
  have mid := next.feature hb branch.toSpanAt
  have send := branch.submitMtu hb.2.1 out.base q.call.tail mid.caller.events
    mid.pre.layout.live (mid.pre.layout.groups (by decide))
  refine (send.plan.map (Q := Assembly.Tick w e sig b)
    (fun _ _ _ _ _ u => .nicRead u.1)).bind ?_
  rintro l a ⟨m,d,paid,sent⟩
  obtain ⟨after,credits⟩ := mid.paid hb paid
  have pos := after.feature hb sent.toSpanAt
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
  exact Or.inr (ret.feature pos (by decide) (by decide) sent.bp
    (sent.base.trans base)
    (by intro; omega) sent.saved (attrByte.equal kept out.equal))

end Kernel.Proofs.Direct.NicExec.Admin
