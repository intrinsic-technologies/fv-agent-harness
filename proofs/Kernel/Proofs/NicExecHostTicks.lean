import Kernel.Proofs.NicExecHostStart

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions PortCodec RunGuardCold

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {model a b c : PlatformState} {k i j : Nat}

theorem PortCodec.AtHost.before (post : AtHost w e sig model i b j c)
    (hb : Booted pin w e model) :
    EgressRun.BeforeTx e sig model j c ∧ NicExec.BeforePost e sig model j c ∧
    RunService.ClearCq c.cpu.external :=
  ⟨post.call.cursor.beforeTx hb,post.call.ingress hb⟩

end Kernel.Proofs.Direct
