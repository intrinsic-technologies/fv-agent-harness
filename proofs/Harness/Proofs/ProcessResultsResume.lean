import Harness.Proofs.ProcessResultsHeader

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 1400000

namespace JobChannel.HTTPS.Agent.ProcessResults
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView
open Kernel.Spec.PageTable Harness.Spec.Runtime
open ToolsShared
open ProcessTools (Mappings)
open ToolsElf (outputCode)
open Controller (word natWord)

variable {r : KernelRun} {k n j l pos : Nat} {s t : CPU} {addr : CoreTransfer.Word} {xs : Bytes}

structure Returned (s t : CPU) (pos : Nat) : Prop where
  site : Binary.Site outputCode t (pos+2)
  same : t.external = s.external
  kept : ∀ i : BitVec 5, i.toNat < 16 → i ≠ 0 → i ≠ 1 → i ≠ 11 → gpr t i = gpr s i

end JobChannel.HTTPS.Agent.ProcessResults
