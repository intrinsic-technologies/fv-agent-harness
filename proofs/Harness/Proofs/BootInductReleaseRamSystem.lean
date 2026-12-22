import Harness.Proofs.BootInductReleaseSendHeader
import Harness.Proofs.IrqPipe
import Harness.Proofs.IrqCuts
import Harness.Proofs.IrqFiniteReplay
import Harness.Proofs.BootInductTrace
import Harness.Proofs.BootInductReleaseDelivery
import Harness.Proofs.WitnessSessionLanding

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2500000

namespace JobChannel.HTTPS.Agent.BootInduct.RamSystem
open Harness.Spec.Runtime Kernel.Spec.Platform Kernel.Spec.Guarantees Kernel.Spec.Layout
open X86.Machine _root_.JobChannel.Harness
open Core (CPU)
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

variable {r : KernelRun} {k n i j u : Nat} {log : Pipes.Tape}
  {ed : Controller.Edition} {s a : CPU} {lane : Pipe} {ans : BitVec 64} {data : Bytes}

noncomputable def prelude (image : r.world.elfController = Controller.Built.image ed)
    (k : Nat) := Classical.choose (Send.pinned_header image k)

noncomputable def canonical (image : r.world.elfController = Controller.Built.image ed)
    (k : Nat) := Classical.choose (Classical.choose_spec (Send.pinned_header image k))

theorem canonical_spec (image : r.world.elfController = Controller.Built.image ed) (k : Nat) :
    ∃ a z, Gate.Steps (Core.start r k ed) (canonical image k) (prelude image k) ∧
      Send.Header (canonical image k) a z ed ∧ Send.SuccessAt (canonical image k) ed ∧
      ∀ n, Core.Projected r k n ed (prelude image k) → Core.Emits r k n (Controller.owner ed) :=
  Classical.choose_spec (Classical.choose_spec (Send.pinned_header image k))

end JobChannel.HTTPS.Agent.BootInduct.RamSystem
