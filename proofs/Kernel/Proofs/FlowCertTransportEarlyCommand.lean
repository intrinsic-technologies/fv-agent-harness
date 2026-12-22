import Kernel.Proofs.FlowCertTransportEarlySubmitPoll
import Kernel.Proofs.NicExecCommandRun
import Kernel.Proofs.FlowCertTransportEarlyQueue

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NetRun.Early
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Registry
open NicAdmin NicAdmin.Submit FlowCert NicBar NicExec.Admin
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y z d c a : PlatformState} {i j k l t u h n : Nat} {r : Regs}

variable {sp ptr dst ret : Addr} {Q : Resume.Post}

theorem pollHistoryKept (plan : Resume.Plan e sig (Kept (PollEdge w e sig)) i b Q) :
    Resume.Plan e sig (Kept (NicAdmin.ReadCheck w e sig)) i b
      (fun j c => Q j c ∧ Span e sig (PC.protect (PollEdge w e sig)) i b j c) := by
  have logged := BootPair.planPairedWith (w := w)
    (H := Span e sig (PC.protect (PollEdge w e sig)) i b) plan (.zero _ _)
    (fun edge step path => ⟨step.logged.1.pre.read.modelReplay,path.snoc edge step.logged⟩)
  exact logged.map fun _ _ _ _ _ u => u.1.relabel u.1.logged.1.pre.read

theorem commandSignalKept (p : NicExec.Admin.Ready h b) (he : EnvValid c6iMetalLayout e)
    (call : Call w e sp ptr ret h (request h) b) :
    Resume.PlanCost e sig (Kept (NicAdmin.ReadCheck w e sig)) 116 i b
      (Issued w e sig sp ptr ret h i b) := by
  apply (pcHistory (aqSignal (sig := sig) (i := i) call he (p.pre.submit p.state.dma p.admin p.aenq) p.state)).weaken
  rintro j y ⟨path,_,original,l,c,d,prior,bell,keep,run,_,signal⟩
  have pre := p.pre.through p.state.dma prior fun q => q.1.live.quiet.2.2
  obtain ⟨watch,arm,paid,events⟩ := sent signal pre run.state p.lo p.hi
    (fun eq => run.credits.trans (p.credit eq)) (run.admin p.admin) (run.aenq p.aenq)
    (fun eq => AdminData.zero bell.data (p.zero eq)) (p.marks.frame keep.acq)
  exact ⟨original,arm,watch,paid.trans run.credits,run.trace.trans events,path⟩

theorem commandRunKept (p : NicExec.Admin.Ready h b) (he : EnvValid c6iMetalLayout e)
    (call : Call w e sp ptr ret h (request h) b) (si : b.cpu.GPR[6] = dst)
    (buf : ReplyBuffer sp dst) (count : b.cpu.GPR[1] = 0x17d78400)
    (nz : NanoTime.mhz b.cpu.external ≠ 0) (low : ret.toNat < 2^30) :
    Resume.Plan e sig (Kept (NicAdmin.ReadCheck w e sig)) i b
      (NicExec.Admin.Returned w e sig sp ptr dst ret h i b) := by
  refine (commandSignalKept (sig := sig) (i := i) p he call).plan.bind ?_
  intro k x q
  have speed := NicExec.Admin.frequency call buf (q.signal.saved call.slot dst).frame
  have poll := pollKept q.signal he call.slot si buf count (by rw [speed]; exact nz) q.armed.polling low

  exact (pollHistoryKept poll).weaken fun done => q.finish done.2 done.1

end Kernel.Proofs.Direct.NetRun.Early
