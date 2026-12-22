import Kernel.Proofs.FlowCertTransportEarlyQueueRoute
import Kernel.Proofs.NicExecCommandFirst
import Kernel.Proofs.FlowCertTransportEarlyGroupRun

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

theorem firstQueueKept (out : FeatureReply w e sig b t regs r start 4
    0x123fe20 0x123fda0 0x209c16 j y) (hb : Booted pin w e b)
    (outer : r[5] = 0x123ffd0) (bar : r[14] = 0xa8000040) :
    Resume.Plan e sig (Kept (Assembly.Tick w e sig b)) j y (fun k z =>
      NicExec.Admin.Failed w e sig b t regs k z ∨ NicExec.Admin.Entered w e sig b t regs start 5 0x208f91 k z) := by
  obtain ⟨i,x,cur,q,fr⟩ := out.cut
  have restore := mtuReturnKept (i := j) (sig := sig) hb.2.1 q.call.ready
    q.call.pc q.call.sp out.saved
  refine (restore.plan.map (Q := Kept (Assembly.Tick w e sig b))
    (fun _ _ _ _ _ u => u.relabel (.nicGuarded u.logged.1))).bind ?_
  intro k z done
  have eq := attrByte.equal (done.frame.mono fun _ hp => (attrByte.protected hb.1 hp).1) out.equal
  obtain ⟨_,_,route⟩ := enterQueuesKept (sig := sig) (b := b) (i := k) hb.2.1 done.ready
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
  exact Or.inr ⟨next.queue hb both path.ready,cmd⟩

theorem queuesKept (s : NicExec.Admin.Start w e sig b t regs r i x) (hb : Booted pin w e b)
    (pre : RunGuardCold.AdminPrefix w e sig b i x) (tables : UserRun.TableFrame b x) :
    Resume.Plan e sig (Kept (Assembly.Tick w e sig b)) i x (fun k z =>
      NicExec.Admin.Failed w e sig b t regs k z ∨ NicExec.Admin.Entered w e sig b t regs i 5 0x208f91 k z) := by
  refine (getKept s hb pre tables).bind ?_
  intro j y first
  refine (setKept first hb).bind ?_
  rintro k z (failed | second)
  · exact .here (.inl failed)
  refine (mtuKept second hb).bind ?_
  rintro l d (failed | third)
  · exact .here (.inl failed)
  exact firstQueueKept third hb s.outer s.bar

end Kernel.Proofs.Direct.NetRun.Early
