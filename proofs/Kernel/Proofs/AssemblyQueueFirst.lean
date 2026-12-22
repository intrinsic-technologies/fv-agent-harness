import Kernel.Proofs.AssemblyQueueArmed
import Kernel.Proofs.AssemblyQueueVisits
import Kernel.Proofs.QueueBootRssEntry
import Kernel.Proofs.QueueBootRxChain

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.Assembly.Slice Kernel.Proofs.Direct.NetRun.DenialVisit
open KeyHandoff
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 420000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {i : Nat}

theorem txAdminOfBoot (hb : Booted pin w e b) : TxAdminPath w e sig b := by
  apply txAdmin hb
  exact {
    enter := fun boot start back ax reply copy src =>
      NicExec.Queue.RssCq.rssCommandCq boot start back ax reply copy src
    post := fun call he boot ready pc sp kept ax base counters prep events tx mac src =>
      call.postCq he boot ready pc sp kept ax base counters prep events tx mac src }

theorem queueVisitsStart : PhysicalStart QueueVisits :=
  queueStart (fun hb => txAdminOfBoot hb)

end Kernel.Proofs.Direct.RunGuardCold
