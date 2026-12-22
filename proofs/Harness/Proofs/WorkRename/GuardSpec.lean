import Harness.Proofs.WorkRename.Spec
import Harness.Proofs.ProcessToolsCut

set_option autoImplicit false

namespace JobChannel.HTTPS.Agent.WorkRename
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open ToolsShared ProcessTools

def Guards : Prop :=
  (∀ {s t : CPU}, Trap s t → Path OffGate s t ∧ OffGate t) ∧
  (∀ {v u : CPU}, ToolsTrace.LocalPath ToolsElf.wrapperCode v u → Path OffGate v u)

end JobChannel.HTTPS.Agent.WorkRename
