import Harness.Proofs.WorkRename.GuardSpec
import Harness.Proofs.ProcessWorkspaceSession
import Harness.Proofs.ProcessResultsEditSpec

set_option autoImplicit false

namespace JobChannel.HTTPS.Agent.WorkRename
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open ToolsShared (CPU)
open ProcessTools (OffGate Path)
open ProcessResults (Entry Request Resume)
open Harness.Spec.Headline Harness.Spec.Runtime
open _root_.JobChannel.Harness (Frame)
open _root_.JobChannel.Harness.Workspace (work)
open Kernel.Spec.Guarantees.ProcessView (Call)
open Harness.Proofs.ProcessWorkspace (Paths)

structure Issue (s t : CPU) (a : JobChannel.Harness.Tools.Action)
    (q : JobChannel.Harness.Tools.Path) : Prop where
  trap : Trap s t
  second : a.second = some q
  short : (ToolsArgs.outputs a).first.length ≤ 256
  short' : (ToolsArgs.outputs a).second.length ≤ 256

structure GuardedRename (r : KernelRun) (k n : Nat) : Prop where
  enter : ∀ {s : CPU} {f : Frame} {a : JobChannel.Harness.Tools.Action},
    Entry s f a → a.tool = .rename →
    ∃ t q, Issue s t a q ∧ ProcessResults.Route s t ∧ Path OffGate s t ∧ OffGate t ∧
      Request t 0x225d
  arguments : ∀ {s t : CPU} {f : Frame} {a q} {i j : Nat},
    Issue s t a q → Entry s f a → Paths r k n → ToolIO.Accepted r k j i f a →
    ProcessTools.Sample r j 1 t → Call large r.state 1 j → j < k+n →
    ToolIO.Arguments (r.state j) 1 (.rename (work a.first) (work q))
  returned : ∀ {s t u : CPU} {f : Frame} {a q} {e : ResultIO.Event},
    Issue s t a q → Entry s f a → Kernel.Spec.Guarantees.ProcessView.Files.History large r.state k (k+n) →
    ToolIO.Arguments (r.state e.issue) 1 (.rename (work a.first) (work q)) →
    Resume r k n e t u 0x225d →
    ∃ v, ProcessResults.Route u v ∧ Path OffGate u v ∧
      ProcessResults.Edit.Returned r k e (.rename (work a.first) (work q)) s v 0x19e6 a ∧
      Resident v.external 0x100040220 (ToolsArgs.outputs a).second

end JobChannel.HTTPS.Agent.WorkRename
