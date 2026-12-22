import Harness.Proofs.ProcessWorkspaceInputs
import Harness.Proofs.ProcessWorkOpenClosedSpec

set_option autoImplicit false
namespace Harness.Proofs.ProcessWorkspace
open JobChannel.HTTPS.Agent

def ForPrefix (P : KernelRun → Nat → Nat → Prop) : Prop :=
  AfterStart fun r k n => AllocationVacancy r k (n-1) → OpenTwo r k n → P r k n

structure Direct (r : KernelRun) (k n : Nat) : Prop where
  startup : Startup r k n
  rejected : Rejected r k n
  listing : Command r k n .listDir
  read : Command r k n .readFile
  write : Command r k n .writeFile
  stat : Command r k n .stat
  chmod : Command r k n .chmod
  rename : Command r k n .rename

end Harness.Proofs.ProcessWorkspace
