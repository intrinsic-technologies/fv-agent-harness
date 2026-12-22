import Kernel.Proofs.NicExecCommandFields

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

theorem Start.get (s : Start w e sig b t regs r i x) (hb : Booted pin w e b)
    (pre : RunGuardCold.AdminPrefix w e sig b i x) (tables : UserRun.TableFrame b x) :
    Resume.Plan e sig (Assembly.Tick w e sig b) i x
      (FeatureReply w e sig b t regs r i 2 0x123fde0 0x123fd60 0x209b05) := by
  apply ((s.run hb).map (Q := Assembly.Tick w e sig b)
    (fun _ _ _ _ _ u => .nicRead u.1)).weaken
  rintro k z ⟨j,y,req,out⟩
  have pos := (s.cursor pre tables).feature hb req.sent.toSpanAt
  exact out.feature pos (by decide) (by decide) req.sent.bp (req.sent.base.trans s.r12)
    (by intro; omega) req.sent.saved (attrByte.equal (attrByte.span hb.1 req.sent.frame) s.equal)

theorem FeatureReply.set (out : FeatureReply w e sig b t regs r start 2
    0x123fde0 0x123fd60 0x209b05 j y) (hb : Booted pin w e b) :
    Resume.Plan e sig (Assembly.Tick w e sig b) j y (fun k z =>
      Failed w e sig b t regs k z ∨
      FeatureReply w e sig b t regs r start 3 0x123fe20 0x123fda0 0x209b96 k z) := by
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
  have pos := ((next.feature hb branch.toSpanAt).feature hb mask.toSpanAt).feature hb sent.toSpanAt
  have ready : Ready 3 a := ⟨by decide,by decide,pos.pre,by intro; omega,by intro; omega,
    pos.marks,pos.caller.events,pos.caller.admin,pos.caller.aenq⟩
  have run := ready.run (i := l) (sig := sig) (sp := 0x123fd58) (ptr := 0x123fe20)
    (ret := 0x209b96) (dst := 0x123fda0) hb.2.1 sent.call sent.si (by decide) sent.cx
    pos.caller.report.session.nonzero (by decide)
  apply (run.map (Q := Assembly.Tick w e sig b) (fun _ _ _ _ _ u => .nicRead u.1)).weaken
  intro n v ret
  have kept := branch.frame.trans (mask.frame.trans sent.frame)
  exact Or.inr (ret.feature pos (by decide) (by decide) sent.bp
    (sent.base.trans (mask.base.trans (branch.base.trans out.base)))
    (fun _ => sent.r14.trans mask.zero) sent.saved (attrByte.equal (attrByte.span hb.1 kept) out.equal))

end Kernel.Proofs.Direct.NicExec.Admin
