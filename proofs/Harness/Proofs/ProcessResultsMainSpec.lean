import Harness.Proofs.ProcessResultsAssembly
import Harness.Proofs.ProcessToolsCut

set_option autoImplicit false
namespace JobChannel.HTTPS.Agent.ProcessResults
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open ToolsShared Harness.Spec.Headline
open ProcessTools (OffGate)

def GuardedHeader : Prop :=
  ∀ {main origin s : CPU} {result}, Output origin s result → Caller main origin →
    stackPtr origin = 0x103fefeb0 → gpr main 5 = 0x103feffb0 →
    memLoad origin.external 0x103feff50 64 = gpr main 12 →
    ∃ t, ProcessTools.Path OffGate s t ∧ HeaderTrap t (ResultIO.finish result.1 result.2) ∧
      Descriptor t ∧ stackPtr t = stackPtr main ∧ gpr t 5 = gpr main 5 ∧
      gpr t 14 = 1 ∧ SameArgv origin t ∧
      memLoad t.external 0x103feffb8 64 = memLoad origin.external 0x103feffb8 64 ∧
      gpr t 12 = gpr main 12 ∧ gpr t 13 = 4096

end JobChannel.HTTPS.Agent.ProcessResults
