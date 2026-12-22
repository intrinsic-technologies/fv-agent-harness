import Kernel.Proofs.NicExecQueueReentry
import Kernel.Proofs.NicExecRssCall
import Kernel.Proofs.NicExecRssLink

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicExec.Queue
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Definitions Registry EntryRestore.Handoff
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a d x : PlatformState} {t l i : Nat} {r : Regs}

theorem RssCall.failed (call : RssCall w e sig b r t a l d)
    (he : EnvValid c6iMetalLayout e) (ready : NicBar.Ready w e x)
    (pc : x.cpu.RIP = 0x20a044) (sp : x.cpu.GPR[4] = 0x123fdf0)
    (kept : Frame (Window 0x123fe70 32) d.cpu.external x.cpu.external)
    (ax : x.cpu.GPR[0].setWidth 32 = 0) :
    Resume.PlanCost e sig (PC.protect (Guarded w e sig)) 11 i x (fun _ y =>
      StringStep x y ∧ ∃ z, FlowCert.SubmitResult w e r 0x209134 0 x z ∧
        Advance w e 0x208ed0 z y) := by
  obtain ⟨_,_,_,_,_,rss⟩ := call.entry
  have resume := StringStep.submitRssReturn (sig := sig) (i := i) rss he ready pc sp kept (by decide)
  rw [ite_eq_left ax] at resume
  refine resume.bind (m := 2) ?_
  rintro k z ⟨fields,done⟩
  apply (failureString he done.ready (.inr (.inr (.inr done.pc))) (by rw [done.ax]; rfl)).weaken
  exact fun failed => ⟨fields.trans failed.1,z,done,failed.2⟩

theorem RssCall.post (call : RssCall w e sig b r t a l d)
    (he : EnvValid c6iMetalLayout e) (hb : Booted pin w e b) (ready : NicBar.Ready w e x)
    (pc : x.cpu.RIP = 0x20a044) (sp : x.cpu.GPR[4] = 0x123fdf0)
    (kept : Frame (Window 0x123fe70 32) d.cpu.external x.cpu.external)
    (ax : x.cpu.GPR[0].setWidth 32 ≠ 0) (base : r[14] = 0xa8000040)
    (counters : Counters x.cpu.external) (prep : RunService.Preparing e sig b i x)
    (events : NicBar.EventState 0 false x) (tx : EgressRun.BeforeTx e sig b i x)
    (mac : EgressRun.Adopted w e sig b i) :
    Resume.PlanCost e sig (PC.protect (AdminCheck w e sig)) 560 i x
      (PostedRss w e sig b r i x) := by
  obtain ⟨_,_,_,_,_,rss⟩ := call.entry
  have resume := StringStep.submitRssReturn (sig := sig) (i := i) rss he ready pc sp kept (by decide)
  rw [ite_eq_right ax] at resume
  refine (resume.history.map (Q := PC.protect (AdminCheck w e sig))
    (fun _ _ _ _ _ q => ⟨.inr (.inr q.1),q.2⟩)).bind (m := 551) ?_
  rintro k z ⟨path,_,fields,done⟩
  exact postAfterRss he hb path fields done base counters prep events tx mac

end Kernel.Proofs.Direct.NicExec.Queue
