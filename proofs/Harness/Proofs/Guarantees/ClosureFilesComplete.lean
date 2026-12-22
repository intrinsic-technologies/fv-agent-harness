import Harness.Proofs.Guarantees.ClosureFilesAtBoot
import Kernel.Proofs.ProcessOutsideComplete

namespace Harness.Proofs.Headline
set_option autoImplicit false

theorem closeFilesComplete : FileAccessIsolationAtCuts ∧ ChildConfinementAtCuts ∧ FilesOutsideWorkUnchangedAtCuts :=
  closeFilesAtBoot Kernel.Proofs.Direct.ProcessFiles.outsideUpdates

end Harness.Proofs.Headline
