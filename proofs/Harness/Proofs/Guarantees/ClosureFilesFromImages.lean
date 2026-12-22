import Harness.Proofs.Guarantees.ClosureFiles
import Kernel.Proofs.ProcessSwitchPeerCut
import Kernel.Proofs.ProcessSwitchAnswerReturns

set_option autoImplicit false
namespace Harness.Proofs.Headline

open Kernel.Spec.Guarantees (Booted)
open Kernel.Proofs.Direct

theorem closeFilesFromImages (cuts : ProcessSwitch.ImageCuts) :
    ProcessLaunch.FreshVisits ∧ (ProcessFiles.OutsideUpdates → FileAccessIsolationAtCuts ∧ ChildConfinementAtCuts) := by
  refine ⟨ProcessSwitch.freshVisitsOfImages cuts, ?_⟩
  intro updates
  have returns : ∀ {w e sig b}, Booted pin w e b → ProcessSwitch.AnswerReturns w e sig b := by
    intro w e sig b _
    exact ProcessSwitch.ImageCuts.answerReturns cuts
  exact ⟨closeFileAccessIsolation (@returns) updates, closeChildConfinement (@returns) updates⟩

end Harness.Proofs.Headline
