import Harness.Proofs.ProcessToolsCut
import Harness.Proofs.ToolsElfInvoke

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ProcessResults
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open ToolsShared
open ToolsElf (dispatchCode target)
open _root_.JobChannel.Harness (Tool)

def SelectToolTraced : Prop :=
  ∀ {s : CPU} (tool : Tool), Binary.Site dispatchCode s 0x18e1 →
    dword s 3 = BitVec.ofNat 32 tool.tag.toNat →
    ∃ t, ToolsTrace.Cursor dispatchCode s t (target tool) ∧ gpr t = gpr s ∧
      ∃ u, ToolsTrace.Step s u ∧ ProcessTools.Path ProcessTools.OffGate u t

def RejectToolTraced : Prop :=
  ∀ {s : CPU}, Binary.Site dispatchCode s 0x199b →
    ∃ t, ToolsTrace.Cursor dispatchCode s t 0x19a9 ∧
      gpr t = setReg (setReg (gpr s) 7 0x10000c000) 6 0x100003243 ∧
      ProcessTools.Path ProcessTools.OffGate s t

end JobChannel.HTTPS.Agent.ProcessResults
