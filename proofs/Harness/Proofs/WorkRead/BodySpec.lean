import Harness.Proofs.WorkRead.LoopSpec
import Harness.Proofs.ProcessToolsCut

set_option autoImplicit false
namespace JobChannel.HTTPS.Agent.WorkRead
open X86 JobChannel.Startup JobChannel.Gate
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open ToolsShared (CPU)
open ProcessTools (OffGate)
open ProcessResults (SavedSlots PartialReply)
open ToolsEffects (body1d87)

structure Segment (s t : CPU) : Prop where
  path : ProcessTools.Path OffGate s t
  saved : SavedSlots s t

def Reply (s : CPU) : Prop :=
  ∃ t result, ProcessTools.Path OffGate s t ∧ ProcessResults.Output s t result

structure ErrorReplies : Prop where
  denied : ∀ {a s}, Context a s → Binary.Site body1d87 s 0x1d9c →
    PartialReply s [] → gpr s 15 = 0 → (gpr s 0).toInt < 0 → Reply s
  failed : ∀ {a s xs}, Context a s → Binary.Site body1d87 s 0x1dca →
    PartialReply s xs → (gpr s 13).toInt < 0 → Reply s

end JobChannel.HTTPS.Agent.WorkRead
