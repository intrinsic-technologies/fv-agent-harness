import Harness.Proofs.Guarantees.ClosureFilesFromImages
import Harness.Proofs.Guarantees.ClosureLaunch

namespace Harness.Proofs.Headline
open Kernel.Proofs.Direct
set_option autoImplicit false

theorem closeFilesAtBoot (updates : ProcessFiles.OutsideUpdates) :
    FileAccessIsolationAtCuts ∧ ChildConfinementAtCuts ∧ FilesOutsideWorkUnchangedAtCuts := by
  obtain ⟨isolation, confinement⟩ := (closeFilesFromImages closeLaunchAtBoot.1).2 updates
  exact ⟨isolation, confinement, closeOutsideFilesUnchanged updates⟩

end Harness.Proofs.Headline
