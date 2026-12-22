import Kernel.Proofs.FlowCertTransportEarlyRss
import Kernel.Proofs.NicExecQueueTicks
import Kernel.Proofs.FlowCertAdminBar
import Kernel.Proofs.FlowCertTransportEarlyNestedSubmit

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
set_option maxHeartbeats 600000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y z d c a b₀ : PlatformState} {i j k l t u h n : Nat}

variable {r regs : Regs} {m : Ram}

theorem rssWithEventsKept (he : EnvValid c6iMetalLayout e)
    (h : FlowCert.SubmitResume w e FlowCert.rxSqBytes r 0x209134 x)
    (prior : BeforePost e sig b i x) (ax : x.cpu.GPR[0].setWidth 32 ≠ 0)
    (reply : FlowCert.SqReply 8 0x1044 m) (copy : FlowCert.QueueCopy 8 m x.cpu.external)
    (events : NicBar.EventState 0 false x) :
    Resume.PlanCost e sig (Kept (NicAdmin.ReadCheck w e sig)) 545 i x (fun j y =>
      RssCall w e sig b r i x j y ∧ NicBar.ControlRun 0 false e sig i x j y ∧
      y.nic.dev.ctrl.credits = x.nic.dev.ctrl.credits) := by
  have start := submitRxKept (i := i) (sig := sig) he h.ready h.pc h.r14 h.bx ax h.reads
    (reply.stack copy (by decide))
  apply ((pcHistory start).map (Q := Kept (NicAdmin.ReadCheck w e sig))
    (fun _ _ _ _ _ g => g.relabel (.inl g.logged.1))).bind (m := 4*128+19)
  rintro k z ⟨left,_,step,route⟩
  obtain ⟨middle,kept⟩ := prior.guarded (w := w) (left.map fun _ _ _ _ _ p => p.1)
  have rss := rssControlKept (i := k) (sig := sig) route he middle.noBuffers h.sp h.bp h.saved
  apply ((pcHistory rss).map (Q := Kept (NicAdmin.ReadCheck w e sig))
    (fun _ _ _ _ _ g => g.relabel (.inr (.inl g.logged.1.1)))).weaken
  rintro j y ⟨right,_,finish,entry,frame⟩
  have path := right.map (Q := PC.protect (FlowCert.Guarded w e sig))
    fun _ _ _ _ _ g => ⟨g.1.1,g.2⟩
  have quiet := (left.map (Q := NicBar.ControlQuiet e sig)
    fun _ _ _ _ _ q => .ofQuiet q.1.1).trans (right.map fun _ _ _ _ _ q => q.1.2)
  refine ⟨⟨step.trans finish,middle.through path ?_,kept.trans frame,k,z,left,route,path,entry⟩,
    events.through quiet⟩
  intro l a c o q
  obtain ⟨_,bus,bar⟩ := q.1.1.retiredBar
  exact .quiet q.1.1.live.quiet.2.2 ⟨_,bus.ram,bar⟩

theorem rssCommandKept (hb : Booted pin w e b) (start : AtCaller w e sig b t regs 9 i x)
    (back : FlowCert.SubmitResume w e FlowCert.rxSqBytes r 0x209134 x)
    (ax : x.cpu.GPR[0].setWidth 32 ≠ 0)
    (reply : FlowCert.SqReply 8 0x1044 m) (copy : FlowCert.QueueCopy 8 m x.cpu.external) :
    Resume.PlanCost e sig (Kept (Assembly.Tick w e sig b)) 545 i x
      (RssEntered w e sig b t regs r i x) := by
  have path := rssWithEventsKept hb.2.1 back start.rx ax reply copy start.events
  apply (path.map (Q := Kept (Assembly.Tick w e sig b)) (fun _ _ _ _ _ q => q.relabel (.nicRead q.logged.1))).weaken
  rintro j y ⟨out,ctrl,credits⟩
  obtain ⟨post,hist,call⟩ := out.advance hb start ctrl
  exact ⟨call,post,out,hist,ctrl,credits⟩

end Kernel.Proofs.Direct.NetRun.Early
