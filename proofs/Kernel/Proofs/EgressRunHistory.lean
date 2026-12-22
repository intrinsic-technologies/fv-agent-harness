import Kernel.Proofs.EgressRunStartup
import Kernel.Proofs.EgressRunAdopt
import Kernel.Proofs.RunMacEarly

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.EgressRun
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Proofs.Checked.Ena
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1150000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c : PlatformState} {o : StepObs} {i j k : Nat}

theorem BeforeTx.quiet (pre : BeforeTx e sig b i a) (hb : Booted pin w e b)
    (path : Span e sig (NicExec.Quiet w e sig) i a j c) : BeforeTx e sig b j c := by
  apply pre.span hb
  apply path.map
  intro _ _ _ _ _ step
  unfold QuietTx Tx.txDoorbellWrites
  rw [step.tracked.quiet.2.2]
  rfl

theorem CopyPhase.ofFresh (pre : RunMac.Fresh w e sig b k)
    (admin : NicAdmin.History w e sig b k (traceWith e sig b k))
    (two : (traceWith e sig b k).nic.dev.adminHead = 2)
    (clean : (traceWith e sig b k).nic.dev.ctrl.failed = false)
    (unicast : w.deviceMac.isValidUnicast = true) :
    CopyPhase w e sig b k 0 :=
  .start admin two clean unicast pre.pre pre.hist pre.off pre.unused

end Kernel.Proofs.Direct.EgressRun
