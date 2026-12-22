import Kernel.Proofs.FlowCertTransportEarlyRssCommand
import Kernel.Proofs.FlowCertTransportEarlyRxLink
import Kernel.Proofs.NicExecRssReturn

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

variable {r : Regs}

theorem postAfterRssKept (he : EnvValid c6iMetalLayout e) (hb : Booted pin w e b)
    (history : Span e sig (PC.protect (Guarded w e sig)) i x k z)
    (fields : StringStep x z) (done : FlowCert.SubmitResult w e r 0x209134 1 x z)
    (base : r[14] = 0xa8000040) (counters : Counters x.cpu.external)
    (prep : RunService.Preparing e sig b i x) (events : NicBar.EventState 0 false x)
    (tx : EgressRun.BeforeTx e sig b i x) (mac : EgressRun.Adopted w e sig b i) :
    Resume.PlanCost e sig (Kept (AdminCheck w e sig)) 551 k z
      (PostedRss w e sig b r i x) := by
  have quiet : Span e sig (Quiet w e sig) i x k z := history.map fun _ _ _ _ _ q => q.1.1
  obtain ⟨control,credits⟩ := events.throughQuiet quiet
  have words := counters.frame (done.frame.mono fun _ hp => (counterProtected hb.1 hp).1)
  have traced := history.fold (NicBar.RxHistory w e sig b i x)
    ⟨tx,mac,rfl,fun _ lo hi => by omega⟩
    (fun _ _ _ _ prev edge q => historyGuard prev hb edge q.1)
  have ok : z.cpu.GPR[0].setWidth 32 ≠ 0 := by rw [done.ax]; decide
  apply (postRxPCKept he hb done.ready done.pc ok (done.r14.trans base) words
    (prep.through quiet).1 control.state traced.tx traced.mac).weaken
  rintro j y ⟨df,post⟩
  refine ⟨fields.trans df,control.trans post.control,post.credits.trans credits,
    ⟨post.history.tx,post.history.mac,post.history.flag.trans traced.flag,?_⟩,k,z,history,done,post⟩
  intro t lo hi
  rcases Nat.lt_or_ge t k with left | right
  · exact traced.steps t lo left
  · exact post.history.steps t right hi

theorem rssFailedKept (call : RssCall w e sig b r t a l d)
    (he : EnvValid c6iMetalLayout e) (ready : NicBar.Ready w e x)
    (pc : x.cpu.RIP = 0x20a044) (sp : x.cpu.GPR[4] = 0x123fdf0)
    (kept : Frame (Window 0x123fe70 32) d.cpu.external x.cpu.external)
    (ax : x.cpu.GPR[0].setWidth 32 = 0) :
    Resume.PlanCost e sig (Kept (Guarded w e sig)) 11 i x (fun _ y =>
      StringStep x y ∧ ∃ z, FlowCert.SubmitResult w e r 0x209134 0 x z ∧
        NicExec.Queue.Advance w e 0x208ed0 z y) := by
  obtain ⟨_,_,_,_,_,rss⟩ := call.entry
  have resume := submitRssReturnKept (sig := sig) (i := i) rss he ready pc sp kept (by decide)
  rw [ite_eq_left ax] at resume
  refine resume.bind (m := 2) ?_
  rintro k z ⟨fields,done⟩
  apply (failureStringKept he done.ready (.inr (.inr (.inr done.pc))) (by rw [done.ax]; rfl)).weaken
  exact fun failed => ⟨fields.trans failed.1,z,done,failed.2⟩

theorem rssPostKept (call : RssCall w e sig b r t a l d)
    (he : EnvValid c6iMetalLayout e) (hb : Booted pin w e b) (ready : NicBar.Ready w e x)
    (pc : x.cpu.RIP = 0x20a044) (sp : x.cpu.GPR[4] = 0x123fdf0)
    (kept : Frame (Window 0x123fe70 32) d.cpu.external x.cpu.external)
    (ax : x.cpu.GPR[0].setWidth 32 ≠ 0) (base : r[14] = 0xa8000040)
    (counters : Counters x.cpu.external) (prep : RunService.Preparing e sig b i x)
    (events : NicBar.EventState 0 false x) (tx : EgressRun.BeforeTx e sig b i x)
    (mac : EgressRun.Adopted w e sig b i) :
    Resume.PlanCost e sig (Kept (AdminCheck w e sig)) 560 i x
      (PostedRss w e sig b r i x) := by
  obtain ⟨_,_,_,_,_,rss⟩ := call.entry
  have resume := submitRssReturnKept (sig := sig) (i := i) rss he ready pc sp kept (by decide)
  rw [ite_eq_right ax] at resume
  refine ((pcHistory resume).map (Q := Kept (AdminCheck w e sig))
    (fun _ _ _ _ _ q => q.relabel (.inr (.inr q.logged.1)))).bind (m := 551) ?_
  rintro k z ⟨path,_,fields,done⟩
  exact postAfterRssKept he hb path fields done base counters prep events tx mac

end Kernel.Proofs.Direct.NetRun.Early
