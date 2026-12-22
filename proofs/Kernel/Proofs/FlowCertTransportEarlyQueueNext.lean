import Kernel.Proofs.FlowCertTransportEarlyQueueReentry
import Kernel.Proofs.NicExecQueueReplies

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NetRun.Early
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Registry
open EntryRestore.Handoff (StringStep)
open NicExec NicExec.Queue
open NicAdmin.Submit (CallReturned)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y z d c a b₀ : PlatformState} {i j k l t u h n : Nat}

variable {r regs : Regs} {ret prior base value : Addr} {cmd : ByteArray} {m : Ram}

theorem followingCommandKept (hb : Booted pin w e b) (start : NicExec.Queue.AtCaller w e sig b t regs h i x)
    (bound : h < 13)
    (plan : Resume.PlanCost e sig (Kept (Guarded w e sig)) n i x
      (fun _ y => StringStep x y ∧ NicExec.Queue.Reentered w e r prior cmd ret x y)) :
    Resume.PlanCost e sig (Kept (Assembly.Tick w e sig b)) n i x
      (NicExec.Queue.Entered w e sig b t regs h cmd ret r[14] i x) := by
  apply ((reentryKept plan).map (Q := Kept (Assembly.Tick w e sig b))
    (fun _ _ _ _ _ q => q.relabel (.nicGuarded q.logged.1))).weaken
  rintro j y ⟨path,entry⟩
  have request := entry.command (h := h) path hb.1 start.tail bound
  obtain ⟨after,hist,ctrl,credits⟩ := path.advance hb start request.call.ready
  exact ⟨request,after,path,hist,ctrl,credits⟩

theorem txSqCommandKept (hb : Booted pin w e b) (start : NicExec.Queue.AtCaller w e sig b t regs 6 i x)
    (back : FlowCert.SubmitResume w e FlowCert.txCqBytes r 0x208f91 x)
    (bp : r[5] = 0x123ffd0) (ax : x.cpu.GPR[0].setWidth 32 ≠ 0)
    (reply : FlowCert.CqReply 5 0 m) (copy : FlowCert.QueueCopy 5 m x.cpu.external) :
    Resume.PlanCost e sig (Kept (Assembly.Tick w e sig b)) 52 i x
      (NicExec.Queue.Entered w e sig b t regs 6 FlowCert.txSqBytes 0x209028 r[14] i x) :=
  followingCommandKept hb start (by decide) (nextTxSqStringKept hb.2.1 back bp ax reply copy)

theorem rxCqCommandKept (hb : Booted pin w e b) (start : NicExec.Queue.AtCaller w e sig b t regs 7 i x)
    (back : FlowCert.SubmitResume w e FlowCert.txSqBytes r 0x209028 x)
    (bp : r[5] = 0x123ffd0) (ax : x.cpu.GPR[0].setWidth 32 ≠ 0)
    (reply : FlowCert.SqReply 6 0x1040 m) (copy : FlowCert.QueueCopy 6 m x.cpu.external) :
    Resume.PlanCost e sig (Kept (Assembly.Tick w e sig b)) 47 i x
      (NicExec.Queue.Entered w e sig b t regs 7 FlowCert.rxCqBytes 0x20909d r[14] i x) :=
  followingCommandKept hb start (by decide) (nextRxCqStringKept hb.2.1 back bp ax reply copy)

theorem rxSqCommandKept (hb : Booted pin w e b) (start : NicExec.Queue.AtCaller w e sig b t regs 8 i x)
    (back : FlowCert.SubmitResume w e FlowCert.rxCqBytes r 0x20909d x)
    (bp : r[5] = 0x123ffd0) (ax : x.cpu.GPR[0].setWidth 32 ≠ 0)
    (reply : FlowCert.CqReply 7 1 m) (copy : FlowCert.QueueCopy 7 m x.cpu.external) :
    Resume.PlanCost e sig (Kept (Assembly.Tick w e sig b)) 52 i x
      (NicExec.Queue.Entered w e sig b t regs 8 FlowCert.rxSqBytes 0x209134 r[14] i x) :=
  followingCommandKept hb start (by decide) (nextRxSqStringKept hb.2.1 back bp ax reply copy)

theorem commandAfterTxCqKept (q : NicExec.Queue.Command w e 5 FlowCert.txCqBytes 0x208f91 base x)
    (back : CallReturned w e 0x123fde8 0x123ff60 0x123fed8 0x209f53 5 x y)
    (hb : Booted pin w e b) (start : NicExec.Queue.AtCaller w e sig b t regs 6 i y)
    (ax : y.cpu.GPR[0].setWidth 32 ≠ 0) (reply : FlowCert.CqReply 5 0 y.cpu.external) :
    Resume.PlanCost e sig (Kept (Assembly.Tick w e sig b)) 52 i y
      (NicExec.Queue.Entered w e sig b t regs 6 FlowCert.txSqBytes 0x209028 base i y) := by
  obtain ⟨⟨_,done,bp,rfl⟩,copy⟩ := q.returned back
  exact txSqCommandKept hb start done bp ax reply (copy ax)

theorem commandAfterTxSqKept (q : NicExec.Queue.Command w e 6 FlowCert.txSqBytes 0x209028 base x)
    (back : CallReturned w e 0x123fde8 0x123ff60 0x123fed8 0x209f53 6 x y)
    (hb : Booted pin w e b) (start : NicExec.Queue.AtCaller w e sig b t regs 7 i y)
    (ax : y.cpu.GPR[0].setWidth 32 ≠ 0) (reply : FlowCert.SqReply 6 0x1040 y.cpu.external) :
    Resume.PlanCost e sig (Kept (Assembly.Tick w e sig b)) 47 i y
      (NicExec.Queue.Entered w e sig b t regs 7 FlowCert.rxCqBytes 0x20909d base i y) := by
  obtain ⟨⟨_,done,bp,rfl⟩,copy⟩ := q.returned back
  exact rxCqCommandKept hb start done bp ax reply (copy ax)

theorem commandAfterRxCqKept (q : NicExec.Queue.Command w e 7 FlowCert.rxCqBytes 0x20909d base x)
    (back : CallReturned w e 0x123fde8 0x123ff60 0x123fed8 0x209f53 7 x y)
    (hb : Booted pin w e b) (start : NicExec.Queue.AtCaller w e sig b t regs 8 i y)
    (ax : y.cpu.GPR[0].setWidth 32 ≠ 0) (reply : FlowCert.CqReply 7 1 y.cpu.external) :
    Resume.PlanCost e sig (Kept (Assembly.Tick w e sig b)) 52 i y
      (NicExec.Queue.Entered w e sig b t regs 8 FlowCert.rxSqBytes 0x209134 base i y) := by
  obtain ⟨⟨_,done,bp,rfl⟩,copy⟩ := q.returned back
  exact rxSqCommandKept hb start done bp ax reply (copy ax)

end Kernel.Proofs.Direct.NetRun.Early
