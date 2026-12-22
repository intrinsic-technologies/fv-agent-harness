import Harness.Proofs.ProcessToolsCommandCuts
import Harness.Proofs.Guarantees.KernelClauses

set_option autoImplicit false
namespace Harness.Proofs.Headline
open JobChannel.HTTPS.Agent

theorem closeCommandAcceptance (plans : ProcessTools.CommandPlans) : ProcessTools.CommandCuts :=
  ProcessTools.commandCuts pinned plans

end Harness.Proofs.Headline
