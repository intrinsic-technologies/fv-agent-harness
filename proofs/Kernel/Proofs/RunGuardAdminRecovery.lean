import Kernel.Proofs.NicAdminMacAbort
import Kernel.Proofs.FlowCertAdminCoverage
import Kernel.Proofs.NicExecPrePostGuards
import Kernel.Proofs.NicExecPrePostSpan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicAdmin.Mac
open Kernel.Spec.Platform Kernel.Spec.World Kernel.Spec.Execution
set_option autoImplicit false
set_option maxRecDepth 8192

theorem Recovering.cover {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b x y : PlatformState} {i j : Nat} (mac : Recovering x)
    (before : NicExec.BeforePost e sig b i x)
    (q : Span e sig (NicExec.Quiet w e sig) i x j y) :
    Span e sig (RunIngress.BootCheck e sig) i x j y := by
  rcases mac with stopped | ⟨poll,_⟩
  · have idle : FlowCert.AdminQuiet x :=
      ⟨before.dma,⟨before.read,stopped.admin,before.tail,before.txPending⟩,before.aenq,
        .inl ⟨before.pool,before.pending⟩⟩
    refine (idle.cover q (fun step => step.tracked.quiet.2.2) ?_).2
    intro _ _ _ _ step
    obtain ⟨m,ret,frame⟩ := step.retired
    exact ⟨m,ret,frame.mono fun _ hp => .inr hp⟩
  · exact before.noBuffers.coverPoll (.early poll) (NicExec.Quiet.acqSpan q before.dma)

end Kernel.Proofs.Direct.NicAdmin.Mac
