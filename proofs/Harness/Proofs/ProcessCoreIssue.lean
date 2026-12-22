import Harness.Proofs.ProcessCoreCall
import Harness.Proofs.ProcessTransportConnectIssue

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.ProcessCore
open X86.Machine X86Proofs Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView
open Kernel.Spec.Execution Harness.Spec.Runtime
open JobChannel.Startup JobChannel.Controller JobChannel.Gate JobChannel.CoreTransfer
open _root_.JobChannel.Harness (Pipe)
open _root_.Harness.Proofs.ProcessSlotTransport
open Kernel.Proofs.Direct (pin_eq_pinned)
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open Core (CPU)
variable {r : KernelRun} {k n i j l : Nat} {s origin : CPU} {d : Pipe}
  {a : BitVec 64} {pre b : Bytes} {log : Pipes.Tape}

theorem blank_join (h : Core.Unobserved log i j) (g : Core.Unobserved log j l) :
    Core.Unobserved log i l := by
  refine ⟨Nat.le_trans h.1 g.1,?_⟩
  intro t lo hi
  rcases Nat.lt_or_ge t j with lt | le
  · exact h.2 t lo lt
  · exact g.2 t le hi

theorem contact_prepend (h : Core.Unobserved log i j) (g : Core.Contact log j l d b) :
    Core.Contact log i l d b := by
  cases g with
  | none blank => exact .none (blank_join h blank)
  | one left event right => exact .one (blank_join h left) event right

end JobChannel.HTTPS.Agent.ProcessCore
