import Harness.Proofs.ProcessToolsSample
import Harness.Proofs.ProcessToolsData
import Harness.Proofs.ProcessToolsClear

set_option autoImplicit false

namespace JobChannel.HTTPS.Agent.ProcessTools
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec.Execution Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.ProcessView (FirstVisit InitialWindow Fresh Unchanged)
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open ToolsShared Harness.Spec.Runtime
open Harness.Proofs.ProcessSlotTransport (ExecClear)
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

structure ToolsImage (r : KernelRun) (t : Nat) : Prop where
  window : InitialWindow (r.state t).cpu.external 1 ToolsElf.image
  bytes : ProcessView.Loaded (r.state t).cpu.external 1 ToolsElf.image

structure ToolsEntry (r : KernelRun) (k j : Nat) : Prop where
  frame : Unchanged 1 (r.state k) (r.state j)
  image : ToolsImage r j
  fresh : Fresh (r.state j) 0x100000000 0x103feffc0
  clear : ExecClear (r.state j).cpu
  sample : Sample r j 1 (guest r j)
  ip : (guest r j).RIP = Startup.entry
  sp : stackPtr (guest r j) = 0x103feffc0
  loaded : Loaded (guest r j).external
  words : DataWords (guest r j).external

def ToolsLaunch : Prop :=
  ∀ {r : KernelRun} {k n : Nat}, r.world.elfTools = ToolsElf.image →
    FirstUser r.state k → r.Covered (k+n) →
    ToolsImage r k ∧ ∀ j ≤ k+n, FirstVisit r.state 1 j → ToolsEntry r k j

end JobChannel.HTTPS.Agent.ProcessTools
