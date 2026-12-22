import Harness.Proofs.ToolsSharedMemory
import Harness.Proofs.ProcessWorkspaceSpec
import Harness.Proofs.ProcessToolsTrace
import Harness.Proofs.ToolsElfInvoke

set_option autoImplicit false

namespace JobChannel.HTTPS.Agent.WorkStat
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open ToolsShared ToolsElf

def Calls (r : KernelRun) (k n : Nat) : Prop :=
  Harness.Proofs.ProcessWorkspace.Command r k n .stat

def Arguments : Prop :=
  ∀ {s : CPU}, Binary.Site statEntryCode s 0x1b4c →
    ∃ t, ToolsTrace.Cursor statEntryCode s t 0x1b5c ∧
      gpr t 7 = 8 ∧ gpr t 6 = 0x10002c0d0 ∧ gpr t 2 = gpr s 5 - 128 ∧
      stackPtr t = stackPtr s ∧ gpr t 5 = gpr s 5

end JobChannel.HTTPS.Agent.WorkStat
