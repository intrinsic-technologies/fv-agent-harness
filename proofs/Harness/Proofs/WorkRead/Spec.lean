import Harness.Proofs.ProcessWorkspaceSpec
import Harness.Proofs.ProcessResultsFileLoop

set_option autoImplicit false

namespace JobChannel.HTTPS.Agent.WorkRead
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open ToolsShared
open ToolsEffects (body1d87 body1e7f)
open ToolsElf (readEntryCode)

abbrev Calls (r : KernelRun) (k n : Nat) : Prop :=
  Harness.Proofs.ProcessWorkspace.Command r k n .readFile

def OpenTrap : Prop :=
  ∀ {s : CPU}, Binary.Site readEntryCode s 0x1d87 →
    ∃ t, ToolsTrace.Cursor readEntryCode s t 0x1d9a ∧
      gpr t 0 = 4 ∧ gpr t 7 = 0x10002c0d0 ∧ gpr t 6 = 0 ∧ gpr t 2 = 0 ∧
      gpr t 15 = 0 ∧ stackPtr t = stackPtr s ∧ gpr t 5 = gpr s 5

def FailedOpen : Prop :=
  ∀ {s : CPU}, Binary.Site body1d87 s 0x1d9c → Loaded s.external → (gpr s 0).msb = true →
    ∃ t, (∃ u, ToolsTrace.LocalPath body1d87 s u ∧ ToolsTrace.LocalPath body1e7f u t) ∧
      Binary.Site body1e7f t 0x1ecc ∧ t.external = s.external ∧
      gpr t 7 = 0x10000306d ∧ gpr t 6 = gpr s 0 ∧ gpr t 15 = gpr s 15 ∧
      stackPtr t = stackPtr s ∧ gpr t 5 = gpr s 5

def ResetArgs : Prop :=
  ∀ {s : CPU}, Binary.Site body1d87 s 0x1dca →
    ∃ t, ToolsTrace.Cursor body1d87 s t 0x1dd4 ∧ gpr t 7 = 0x10000c000 ∧
      gpr t 13 = gpr s 13 ∧ stackPtr t = stackPtr s ∧ gpr t 5 = gpr s 5

def FailedRead : Prop :=
  ∀ {s : CPU}, Binary.Site body1d87 s 0x1dd9 →
    ∃ t, ToolsTrace.Cursor body1d87 s t 0x1de3 ∧ gpr t 7 = 0x1000030cc ∧
      gpr t 6 = gpr s 13 ∧ stackPtr t = stackPtr s ∧ gpr t 5 = gpr s 5

end JobChannel.HTTPS.Agent.WorkRead
