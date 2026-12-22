import Harness.Proofs.ProcessToolsLaunchSpec

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 1500000

namespace JobChannel.HTTPS.Agent.ProcessTools
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec.Layout
open Kernel.Spec.Guarantees.ProcessView (FirstVisit Fresh Unchanged)
open Kernel.Proofs.Direct.ProcessSwitch (FetchClear)
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open ToolsShared Harness.Spec.Runtime
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

variable {r : KernelRun} {k j : Nat}

theorem ToolsImage.entry (start : ToolsImage r k) (now : ToolsImage r j)
    (first : FirstVisit r.state 1 j) (root : (r.state j).cpu.CR3 = c6iMetalLayout.slotPml4 1)
    (frame : Unchanged 1 (r.state k) (r.state j))
    (fresh : Fresh (r.state j) 0x100000000 0x103feffc0) (fetch : FetchClear (r.state j)) :
    ToolsEntry r k j := by
  have here := guestAtOfProjection (projectedOfRoot first.1 root)
  have maps : Mappings (r.state j) 1 := initialMappings now.window
  have slot : SlotImage (fsRam r j) := firstImage start.window start.bytes frame
  have ip : (guest r j).RIP = Startup.entry := fresh.rip
  exact ⟨frame,now,fresh,fresh_clear fresh fetch,sampleGuest first.1 here maps ip,
    ip,fresh.gpr 4 (by decide),SlotImage.loaded (installed slot),
    wordsOfBytes here maps (loaded_data now.bytes)⟩

end JobChannel.HTTPS.Agent.ProcessTools
