import Kernel.Proofs.NicExecSubmitString
import Kernel.Proofs.EntryRestoreStringSubmit

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicExec.Queue
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.Guarantees
open Kernel.Proofs.Registry EntryRestore.Handoff
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {a b c d : PlatformState} {i n : Nat} {m : Ram} {r : Regs}
  {cmd : ByteArray} {ret prior : Addr}

theorem nextTxSqString (he : EnvValid c6iMetalLayout e)
    (back : FlowCert.SubmitResume w e FlowCert.txCqBytes r 0x208f91 b)
    (bp : r[5] = 0x123ffd0) (ax : b.cpu.GPR[0].setWidth 32 ≠ 0)
    (reply : FlowCert.CqReply 5 0 m) (copy : FlowCert.QueueCopy 5 m b.cpu.external) :
    Resume.PlanCost e sig (PC.protect (Guarded w e sig)) 52 i b
      (fun _ c => StringStep b c ∧ Reentered w e r 0x208f91 FlowCert.txSqBytes 0x209028 b c) := by
  refine (StringStep.submitCq true back he ax reply copy (by decide)).bind (m := 34) ?_
  rintro k d ⟨fields,done,stack⟩
  have ok : d.cpu.GPR[0].setWidth 32 ≠ 0 := by rw [done.ax]; decide
  apply (enterAdminString he (afterTxCqString he done.ready done.pc done.sp
    (done.bp.trans bp) ok stack)).weaken
  exact fun call => ⟨fields.trans call.1,d,done,call.2⟩

theorem nextRxCqString (he : EnvValid c6iMetalLayout e)
    (back : FlowCert.SubmitResume w e FlowCert.txSqBytes r 0x209028 b)
    (bp : r[5] = 0x123ffd0) (ax : b.cpu.GPR[0].setWidth 32 ≠ 0)
    (reply : FlowCert.SqReply 6 0x1040 m) (copy : FlowCert.QueueCopy 6 m b.cpu.external) :
    Resume.PlanCost e sig (PC.protect (Guarded w e sig)) 47 i b
      (fun _ c => StringStep b c ∧ Reentered w e r 0x209028 FlowCert.rxCqBytes 0x20909d b c) := by
  refine (StringStep.submitTxSq back he ax reply copy (by decide)).bind (m := 28) ?_
  rintro k d ⟨fields,done⟩
  have ok : d.cpu.GPR[0].setWidth 32 ≠ 0 := by rw [done.ax]; decide
  apply (enterAdminString he (afterTxSqString he done.ready done.pc done.sp
    (done.bp.trans bp) ok)).weaken
  exact fun call => ⟨fields.trans call.1,d,done,call.2⟩

theorem nextRxSqString (he : EnvValid c6iMetalLayout e)
    (back : FlowCert.SubmitResume w e FlowCert.rxCqBytes r 0x20909d b)
    (bp : r[5] = 0x123ffd0) (ax : b.cpu.GPR[0].setWidth 32 ≠ 0)
    (reply : FlowCert.CqReply 7 1 m) (copy : FlowCert.QueueCopy 7 m b.cpu.external) :
    Resume.PlanCost e sig (PC.protect (Guarded w e sig)) 52 i b
      (fun _ c => StringStep b c ∧ Reentered w e r 0x20909d FlowCert.rxSqBytes 0x209134 b c) := by
  refine (StringStep.submitCq false back he ax reply copy (by decide)).bind (m := 34) ?_
  rintro k d ⟨fields,done,stack⟩
  have ok : d.cpu.GPR[0].setWidth 32 ≠ 0 := by rw [done.ax]; decide
  apply (enterAdminString he (afterRxCqString he done.ready done.pc done.sp
    (done.bp.trans bp) ok stack)).weaken
  exact fun call => ⟨fields.trans call.1,d,done,call.2⟩

theorem failureJoinString (he : EnvValid c6iMetalLayout e)
    (back : FlowCert.SubmitResume w e cmd r ret b) (ax : b.cpu.GPR[0].setWidth 32 = 0)
    (known : ret = 0x208f91 ∨ ret = 0x209028 ∨ ret = 0x20909d ∨ ret = 0x209134) :
    Resume.PlanCost e sig (PC.protect (Guarded w e sig)) 11 i b
      (fun _ c => StringStep b c ∧ ∃ d, FlowCert.SubmitResult w e r ret 0 b d ∧ Advance w e 0x208ed0 d c) := by
  have low : ret.toNat < 2^30 := by rcases known with rfl|rfl|rfl|rfl <;> decide
  refine (StringStep.submitFailed back he ax low).bind (m := 2) ?_
  rintro k d ⟨fields,done⟩
  apply (failureString he done.ready (by rw [done.pc]; exact known)
    (by rw [done.ax]; rfl)).weaken
  exact fun failed => ⟨fields.trans failed.1,d,done,failed.2⟩

end Kernel.Proofs.Direct.NicExec.Queue
