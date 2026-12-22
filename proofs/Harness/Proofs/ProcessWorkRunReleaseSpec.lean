import Harness.Proofs.ProcessWorkOpenClosedSpec

set_option autoImplicit false
namespace Harness.Proofs.ProcessWorkRun
open JobChannel.HTTPS.Agent

abbrev BetweenPipes (r : KernelRun) (k n : Nat) : Prop :=
  ProcessWorkspace.PipeClosed r k n

end Harness.Proofs.ProcessWorkRun
