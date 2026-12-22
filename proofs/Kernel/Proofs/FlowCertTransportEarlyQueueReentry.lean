import Kernel.Proofs.FlowCertTransportEarlyQueueAdvance
import Kernel.Proofs.NicExecQueueCaller

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NetRun.Early
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Registry
open EntryRestore.Handoff (StringStep)
open NicExec NicExec.Queue
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y z d c a b₀ : PlatformState} {i j k l t u h n : Nat}

variable {r regs : Regs} {ret prior base value : Addr} {cmd : ByteArray} {m : Ram}

theorem nextTxSqStringKept (he : EnvValid c6iMetalLayout e)
    (back : FlowCert.SubmitResume w e FlowCert.txCqBytes r 0x208f91 b)
    (bp : r[5] = 0x123ffd0) (ax : b.cpu.GPR[0].setWidth 32 ≠ 0)
    (reply : FlowCert.CqReply 5 0 m) (copy : FlowCert.QueueCopy 5 m b.cpu.external) :
    Resume.PlanCost e sig (Kept (Guarded w e sig)) 52 i b
      (fun _ c => StringStep b c ∧ NicExec.Queue.Reentered w e r 0x208f91 FlowCert.txSqBytes 0x209028 b c) := by
  refine (submitCqKept true back he ax reply copy (by decide)).bind (m := 34) ?_
  rintro k d ⟨fields,done,stack⟩
  have ok : d.cpu.GPR[0].setWidth 32 ≠ 0 := by rw [done.ax]; decide
  apply (enterAdminStringKept he (afterTxCqStringKept he done.ready done.pc done.sp
    (done.bp.trans bp) ok stack)).weaken
  exact fun call => ⟨fields.trans call.1,d,done,call.2⟩

theorem nextRxCqStringKept (he : EnvValid c6iMetalLayout e)
    (back : FlowCert.SubmitResume w e FlowCert.txSqBytes r 0x209028 b)
    (bp : r[5] = 0x123ffd0) (ax : b.cpu.GPR[0].setWidth 32 ≠ 0)
    (reply : FlowCert.SqReply 6 0x1040 m) (copy : FlowCert.QueueCopy 6 m b.cpu.external) :
    Resume.PlanCost e sig (Kept (Guarded w e sig)) 47 i b
      (fun _ c => StringStep b c ∧ NicExec.Queue.Reentered w e r 0x209028 FlowCert.rxCqBytes 0x20909d b c) := by
  refine (submitTxSqKept back he ax reply copy (by decide)).bind (m := 28) ?_
  rintro k d ⟨fields,done⟩
  have ok : d.cpu.GPR[0].setWidth 32 ≠ 0 := by rw [done.ax]; decide
  apply (enterAdminStringKept he (afterTxSqStringKept he done.ready done.pc done.sp
    (done.bp.trans bp) ok)).weaken
  exact fun call => ⟨fields.trans call.1,d,done,call.2⟩

theorem nextRxSqStringKept (he : EnvValid c6iMetalLayout e)
    (back : FlowCert.SubmitResume w e FlowCert.rxCqBytes r 0x20909d b)
    (bp : r[5] = 0x123ffd0) (ax : b.cpu.GPR[0].setWidth 32 ≠ 0)
    (reply : FlowCert.CqReply 7 1 m) (copy : FlowCert.QueueCopy 7 m b.cpu.external) :
    Resume.PlanCost e sig (Kept (Guarded w e sig)) 52 i b
      (fun _ c => StringStep b c ∧ NicExec.Queue.Reentered w e r 0x20909d FlowCert.rxSqBytes 0x209134 b c) := by
  refine (submitCqKept false back he ax reply copy (by decide)).bind (m := 34) ?_
  rintro k d ⟨fields,done,stack⟩
  have ok : d.cpu.GPR[0].setWidth 32 ≠ 0 := by rw [done.ax]; decide
  apply (enterAdminStringKept he (afterRxCqStringKept he done.ready done.pc done.sp
    (done.bp.trans bp) ok stack)).weaken
  exact fun call => ⟨fields.trans call.1,d,done,call.2⟩

theorem failureJoinStringKept (he : EnvValid c6iMetalLayout e)
    (back : FlowCert.SubmitResume w e cmd r ret b) (ax : b.cpu.GPR[0].setWidth 32 = 0)
    (known : ret = 0x208f91 ∨ ret = 0x209028 ∨ ret = 0x20909d ∨ ret = 0x209134) :
    Resume.PlanCost e sig (Kept (Guarded w e sig)) 11 i b
      (fun _ c => StringStep b c ∧ ∃ d, FlowCert.SubmitResult w e r ret 0 b d ∧ NicExec.Queue.Advance w e 0x208ed0 d c) := by
  have low : ret.toNat < 2^30 := by rcases known with rfl|rfl|rfl|rfl <;> decide
  refine (submitFailedKept back he ax low).bind (m := 2) ?_
  rintro k d ⟨fields,done⟩
  apply (failureStringKept he done.ready (by rw [done.pc]; exact known)
    (by rw [done.ax]; rfl)).weaken
  exact fun failed => ⟨fields.trans failed.1,d,done,failed.2⟩

theorem reentryKept (plan : Resume.PlanCost e sig (Kept (Guarded w e sig)) n i x
    (fun _ y => StringStep x y ∧ NicExec.Queue.Reentered w e r prior cmd ret x y)) :
    Resume.PlanCost e sig (Kept (Guarded w e sig)) n i x (fun j y =>
      NicExec.Queue.CallerSpan w e sig i x j y ∧ NicExec.Queue.Reentered w e r prior cmd ret x y) := by
  apply (pcHistory plan).weaken
  rintro j y ⟨path,_,fields,call⟩
  exact ⟨⟨fields,path,call.frame.mono fun _ hp => callerOutside hp⟩,call⟩

theorem returnFailureKept (plan : Resume.PlanCost e sig (Kept (Guarded w e sig)) 11 i x
    (fun _ y => StringStep x y ∧ ∃ z, FlowCert.SubmitResult w e r ret 0 x z ∧
      NicExec.Queue.Advance w e 0x208ed0 z y)) :
    Resume.PlanCost e sig (Kept (Guarded w e sig)) 11 i x (fun j y =>
      NicExec.Queue.CallerSpan w e sig i x j y ∧ ∃ z, FlowCert.SubmitResult w e r ret 0 x z ∧
        NicExec.Queue.Advance w e 0x208ed0 z y) := by
  apply (pcHistory plan).weaken
  rintro j y ⟨path,_,fields,z,result,failed⟩
  exact ⟨⟨fields,path,(result.frame.trans failed.frame).mono fun _ hp => hp.1⟩,z,result,failed⟩

end Kernel.Proofs.Direct.NetRun.Early
