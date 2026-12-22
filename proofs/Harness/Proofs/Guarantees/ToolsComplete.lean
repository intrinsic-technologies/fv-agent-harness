import Harness.Proofs.Guarantees.ToolsCallFrames
import Harness.Proofs.Guarantees.ToolsViewFromFrames

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2200000
set_option backward.isDefEq.lazyWhnfCore true

namespace Harness.Proofs.Headline
open JobChannel.HTTPS.Agent
open ProcessWorkspace

theorem toolsFramesComplete : AfterStart StartView.ToolsFrames :=
  StartView.toolsCallFrames

theorem toolsComplete : ProcessTools.CommandCuts ∧ ProcessWorkspace.AtCuts :=
  toolsAtFrames toolsFramesComplete ProcessTools.Certified.Ret.noncanonicalTransport

end Harness.Proofs.Headline
