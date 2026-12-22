import Kernel.Proofs.NicExecQueueContext
import Kernel.Proofs.NicExecQueueLaunch
import Kernel.Proofs.NicExecQueueEvents

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicExec.Queue
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Registry EntryRestore.Handoff
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

structure Entered (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (t : Nat) (regs : Regs) (h : Nat) (cmd : ByteArray) (ret base : Addr)
    (i : Nat) (x : PlatformState) (j : Nat) (y : PlatformState) : Prop where
  command : Command w e h cmd ret base y
  current : AtCaller w e sig b t regs h j y
  caller : CallerSpan w e sig i x j y
  history : NicBar.RxHistory w e sig b i x j y
  control : NicBar.ControlRun 0 false e sig i x j y
  credits : y.nic.dev.ctrl.credits = x.nic.dev.ctrl.credits

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y : PlatformState} {i j t h n : Nat} {r regs : Regs} {m : Ram}
  {cmd : ByteArray} {ret prior : Addr}

theorem followingCommand (hb : Booted pin w e b) (start : AtCaller w e sig b t regs h i x)
    (bound : h < 13)
    (plan : Resume.PlanCost e sig (PC.protect (Guarded w e sig)) n i x
      (fun _ y => StringStep x y ∧ Reentered w e r prior cmd ret x y)) :
    Resume.PlanCost e sig (Assembly.Tick w e sig b) n i x
      (Entered w e sig b t regs h cmd ret r[14] i x) := by
  apply ((reentry plan).map (Q := Assembly.Tick w e sig b)
    (fun _ _ _ _ _ q => .nicGuarded q.1)).weaken
  rintro j y ⟨path,entry⟩
  have request := entry.command (h := h) path hb.1 start.tail bound
  obtain ⟨after,hist,ctrl,credits⟩ := path.advance hb start request.call.ready
  exact ⟨request,after,path,hist,ctrl,credits⟩

theorem txSqCommand (hb : Booted pin w e b) (start : AtCaller w e sig b t regs 6 i x)
    (back : FlowCert.SubmitResume w e FlowCert.txCqBytes r 0x208f91 x)
    (bp : r[5] = 0x123ffd0) (ax : x.cpu.GPR[0].setWidth 32 ≠ 0)
    (reply : FlowCert.CqReply 5 0 m) (copy : FlowCert.QueueCopy 5 m x.cpu.external) :
    Resume.PlanCost e sig (Assembly.Tick w e sig b) 52 i x
      (Entered w e sig b t regs 6 FlowCert.txSqBytes 0x209028 r[14] i x) :=
  followingCommand hb start (by decide) (nextTxSqString hb.2.1 back bp ax reply copy)

theorem rxCqCommand (hb : Booted pin w e b) (start : AtCaller w e sig b t regs 7 i x)
    (back : FlowCert.SubmitResume w e FlowCert.txSqBytes r 0x209028 x)
    (bp : r[5] = 0x123ffd0) (ax : x.cpu.GPR[0].setWidth 32 ≠ 0)
    (reply : FlowCert.SqReply 6 0x1040 m) (copy : FlowCert.QueueCopy 6 m x.cpu.external) :
    Resume.PlanCost e sig (Assembly.Tick w e sig b) 47 i x
      (Entered w e sig b t regs 7 FlowCert.rxCqBytes 0x20909d r[14] i x) :=
  followingCommand hb start (by decide) (nextRxCqString hb.2.1 back bp ax reply copy)

theorem rxSqCommand (hb : Booted pin w e b) (start : AtCaller w e sig b t regs 8 i x)
    (back : FlowCert.SubmitResume w e FlowCert.rxCqBytes r 0x20909d x)
    (bp : r[5] = 0x123ffd0) (ax : x.cpu.GPR[0].setWidth 32 ≠ 0)
    (reply : FlowCert.CqReply 7 1 m) (copy : FlowCert.QueueCopy 7 m x.cpu.external) :
    Resume.PlanCost e sig (Assembly.Tick w e sig b) 52 i x
      (Entered w e sig b t regs 8 FlowCert.rxSqBytes 0x209134 r[14] i x) :=
  followingCommand hb start (by decide) (nextRxSqString hb.2.1 back bp ax reply copy)

structure RssEntered (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (t : Nat) (regs r : Regs)
    (i : Nat) (x : PlatformState) (j : Nat) (y : PlatformState) : Prop where
  command : NicAdmin.Submit.Call w e 0x123fde8 0x123fe30 0x20a044 9 FlowCert.queueBytes y
  current : AtCaller w e sig b t regs 9 j y
  caller : RssCall w e sig b r i x j y
  history : NicBar.RxHistory w e sig b i x j y
  control : NicBar.ControlRun 0 false e sig i x j y
  credits : y.nic.dev.ctrl.credits = x.nic.dev.ctrl.credits

theorem rssCommand (hb : Booted pin w e b) (start : AtCaller w e sig b t regs 9 i x)
    (back : FlowCert.SubmitResume w e FlowCert.rxSqBytes r 0x209134 x)
    (ax : x.cpu.GPR[0].setWidth 32 ≠ 0)
    (reply : FlowCert.SqReply 8 0x1044 m) (copy : FlowCert.QueueCopy 8 m x.cpu.external) :
    Resume.PlanCost e sig (Assembly.Tick w e sig b) 545 i x
      (RssEntered w e sig b t regs r i x) := by
  have path := rssWithEvents hb.2.1 back start.rx ax reply copy start.events
  apply (path.map (Q := Assembly.Tick w e sig b) (fun _ _ _ _ _ q => .nicRead q.1)).weaken
  rintro j y ⟨out,ctrl,credits⟩
  obtain ⟨post,hist,call⟩ := out.advance hb start ctrl
  exact ⟨call,post,out,hist,ctrl,credits⟩

end Kernel.Proofs.Direct.NicExec.Queue
