import Harness.Proofs.WorkChmodSpec
import Harness.Proofs.ProcessToolsCut
import Harness.Proofs.ProcessWorkspaceSession
import Harness.Proofs.ProcessResultsEditSpec

set_option autoImplicit false

namespace JobChannel.HTTPS.Agent.WorkChmod
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open ToolsShared (CPU Changed)
open ProcessTools (OffGate Sample)
open Harness.Spec.Headline Harness.Spec.Runtime
open _root_.JobChannel.Harness (Frame)
open _root_.JobChannel.Harness.Tools (Action)
open _root_.JobChannel.Harness.Workspace (work mode)
open Kernel.Spec.Guarantees.ProcessView (Call)
open Harness.Proofs.ProcessWorkspace (Paths)

structure GuardedTrap (s t : CPU) (md : Nat) : Prop extends WorkChmod.Trap s t md where
  guarded : ∀ u : CPU, ReadyToStep u → u.RIP = pcAt 0x225f →
    Changed t.external u.external (fun _ => False) → stackPtr u = stackPtr t →
    ∃ v, ProcessTools.Path OffGate u v ∧ Exit s v 0x1f97 ∧ gpr v 0 = gpr u 0

structure GuardedChmod (r : KernelRun) (k n : Nat) : Prop where
  enter : ∀ {s : CPU} {f : Frame} {a : Action}, ProcessResults.Entry s f a → a.tool = .chmod →
    ∃ t, ProcessResults.Route s t ∧ ProcessTools.Path OffGate s t ∧ OffGate t ∧
      match mode a.value with
      | none => ProcessResults.Edit.AtReply s t (if ResultIO.modeLengthError a.value then 0x1eaf else 0x2009)
      | some m => GuardedTrap s t m ∧ ProcessResults.Request t 0x225d
  arguments : ∀ {s t : CPU} {f : Frame} {a : Action} {i j m : Nat},
    GuardedTrap s t m → ProcessResults.Entry s f a → Paths r k n → ToolIO.Accepted r k j i f a →
    Sample r j 1 t → Call large r.state 1 j → j < k+n →
    ToolIO.Arguments (r.state j) 1 (.chmod (work a.first) m)
  returned : ∀ {s t u : CPU} {f : Frame} {a : Action} {e : ResultIO.Event} {m : Nat},
    GuardedTrap s t m → ProcessResults.Entry s f a →
    Kernel.Spec.Guarantees.ProcessView.Files.History large r.state k (k+n) →
    ToolIO.Arguments (r.state e.issue) 1 (.chmod (work a.first) m) →
    ProcessResults.Resume r k n e t u 0x225d →
    ∃ v, ProcessResults.Route u v ∧ ProcessTools.Path OffGate u v ∧
      ProcessResults.Edit.Returned r k e (.chmod (work a.first) m) s v 0x1f97 a ∧
      Resident v.external 0x100030210 (ToolsArgs.outputs a).value

end JobChannel.HTTPS.Agent.WorkChmod
