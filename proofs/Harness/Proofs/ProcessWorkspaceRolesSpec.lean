import Harness.Proofs.ProcessWorkspaceInputs

set_option autoImplicit false
namespace Harness.Proofs.ProcessWorkspace
open Kernel.Spec.Guarantees.ProcessView

def NoFilesAt (p : Fin 16) : Prop :=
  AfterStart fun r k n => User r.state (k+n) p →
    ∀ fd o u, ¬ Files.File (r.state (k+n)) p fd o u

def ServiceNoFiles : Prop := NoFilesAt 0

end Harness.Proofs.ProcessWorkspace
