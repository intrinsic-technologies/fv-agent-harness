import Kernel.Proofs.EgressRunCqBoot
import Kernel.Proofs.NicExecFeatures
import Kernel.Proofs.NicExecFeatureCredit
import Kernel.Proofs.NicExecQueueCaller

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicExec.Features
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Proofs.Checked.Ena Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Registry
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {base b c d : PlatformState} {i j k : Nat} {r : Regs}

theorem SpanAt.bootCq (s : SpanAt w e sig r i b j c) (hb : Booted pin w e base)
    (ring : EgressRun.BootCq e sig base i b) : EgressRun.BootCq e sig base j c :=
  ring.quiet hb (s.path.map fun _ _ _ _ _ q => q.1.1)

theorem Paid.bootCq (h : Paid w e sig r j c k d) (hb : Booted pin w e base)
    (ring : EgressRun.BootCq e sig base j c) : EgressRun.BootCq e sig base k d :=
  ring.bar hb h.credit.result (by decide) (by decide)

end Kernel.Proofs.Direct.NicExec.Features

namespace Kernel.Proofs.Direct.NicExec.Queue
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Registry
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {base x y : PlatformState} {i j : Nat}

theorem CallerSpan.bootCq (h : CallerSpan w e sig i x j y) (hb : Booted pin w e base)
    (ring : EgressRun.BootCq e sig base i x) : EgressRun.BootCq e sig base j y :=
  ring.quiet hb (h.path.map fun _ _ _ _ _ q => q.1.1)

end Kernel.Proofs.Direct.NicExec.Queue
