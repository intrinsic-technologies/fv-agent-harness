import Harness.Proofs.ProcessResultsBody

set_option autoImplicit false

namespace JobChannel.HTTPS.Agent.ProcessResults
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open ToolsShared
open _root_.JobChannel.Harness (text)
open ToolsElf (utfCode)

def Rejected (s : CPU) : Prop :=
  ∃ t, ToolsTrace.Cursor utfCode s t 0x1cb ∧ gpr t 5 = gpr s 5 ∧
    gpr t 13 = gpr s 13 ∧ gpr t 4 = gpr s 4 ∧ gpr t 14 = gpr s 14 ∧ gpr t 12 = gpr s 12

def RejectsInvalidText : Prop :=
  ∀ {s : CPU} {xs : Bytes}, Binary.Site utfCode s 0x2f5 → ReplyBuffer s xs → text xs = false →
    Rejected s

end JobChannel.HTTPS.Agent.ProcessResults
