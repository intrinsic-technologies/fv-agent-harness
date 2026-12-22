import Kernel.Proofs.FlowCertAdminBar
import Kernel.Proofs.NicExecRssSchedule
import Kernel.Proofs.NicExecQueueCommand

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicExec.Queue
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Registry EntryRestore.Handoff
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y : PlatformState} {i j : Nat} {r : Regs} {m : Ram}

theorem rssWithEvents (he : EnvValid c6iMetalLayout e)
    (h : FlowCert.SubmitResume w e FlowCert.rxSqBytes r 0x209134 x)
    (prior : BeforePost e sig b i x) (ax : x.cpu.GPR[0].setWidth 32 ≠ 0)
    (reply : FlowCert.SqReply 8 0x1044 m) (copy : FlowCert.QueueCopy 8 m x.cpu.external)
    (events : NicBar.EventState 0 false x) :
    Resume.PlanCost e sig (PC.protect (NicAdmin.ReadCheck w e sig)) 545 i x (fun j y =>
      RssCall w e sig b r i x j y ∧ NicBar.ControlRun 0 false e sig i x j y ∧
      y.nic.dev.ctrl.credits = x.nic.dev.ctrl.credits) := by
  have start := StringStep.submitRx (i := i) (sig := sig) he h.ready h.pc h.r14 h.bx ax h.reads
    (reply.stack copy (by decide))
  apply (start.history.map (Q := PC.protect (NicAdmin.ReadCheck w e sig))
    (fun _ _ _ _ _ g => ⟨.inl g.1,g.2⟩)).bind (m := 4*128+19)
  rintro k z ⟨left,_,step,route⟩
  obtain ⟨middle,kept⟩ := prior.guarded (w := w) (left.map fun _ _ _ _ _ p => p.1)
  have rss := route.rssControl (i := k) (sig := sig) he middle.noBuffers h.sp h.bp h.saved
  apply (rss.history.map (Q := PC.protect (NicAdmin.ReadCheck w e sig))
    (fun _ _ _ _ _ g => ⟨.inr (.inl g.1.1),g.2⟩)).weaken
  rintro j y ⟨right,_,finish,entry,frame⟩
  have path := right.map (Q := PC.protect (FlowCert.Guarded w e sig))
    fun _ _ _ _ _ g => ⟨g.1.1,g.2⟩
  have quiet := (left.map (Q := NicBar.ControlQuiet e sig)
    fun _ _ _ _ _ q => .ofQuiet q.1.1).trans (right.map fun _ _ _ _ _ q => q.1.2)
  refine ⟨⟨step.trans finish,middle.through path ?_,kept.trans frame,k,z,left,route,path,entry⟩,
    events.through quiet⟩
  intro l a c o q
  obtain ⟨u,bus,bar⟩ := q.1.1.retiredBar
  exact .quiet q.1.1.live.quiet.2.2 ⟨_,bus.ram,bar⟩

end Kernel.Proofs.Direct.NicExec.Queue
