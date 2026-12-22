import Kernel.Proofs.ProcessSwitchAnswerQuiet
import Kernel.Proofs.ProcessSwitchNextChoice

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessSwitch
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
set_option autoImplicit false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b : PlatformState}

theorem ChoiceVisits.answerReturns (choice : ChoiceVisits) :
    AnswerReturns w e sig b := by
  intro j i ip result q x m l wait ready jm ml cov next
  obtain ⟨c,returned,reads,clear⟩ := choice.reply wait ready jm ml cov next
  exact ⟨c,returned,reads,clear,NoDoorbell.answer ready jm ml cov next⟩

theorem ImageCuts.answerReturns (cuts : ImageCuts) :
    AnswerReturns w e sig b :=
  ChoiceVisits.answerReturns (ImageCuts.choice cuts)

end Kernel.Proofs.Direct.ProcessSwitch
