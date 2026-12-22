import Harness.Proofs.ProcessToolsCut
import Harness.Proofs.ProcessResultsStatSpec
import Harness.Proofs.ProcessWorkspaceSession

set_option autoImplicit false
namespace JobChannel.HTTPS.Agent.WorkStat
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open ToolsShared (CPU Changed Spills)
open ProcessTools (OffGate Sample)
open ProcessResults (Entry Resume)
open Harness.Spec.Headline Harness.Spec.Runtime
open _root_.JobChannel.Harness (Frame)
open _root_.JobChannel.Harness.Tools (Action)
open _root_.JobChannel.Harness.Workspace (work)
open Kernel.Spec.Guarantees.ProcessView (Call)
open Harness.Proofs.ProcessWorkspace (Paths)

structure Trap (s t : CPU) : Prop where
  route : ProcessResults.Route s t
  guard : ProcessTools.Path OffGate s t
  request : ProcessResults.Request t 0x225d
  nr : gpr t 0 = 8
  path : gpr t 7 = 0x10002c0d0
  dst : gpr t 6 = stackPtr s + 0x40
  frame : Changed s.external t.external (Spills s 2)
  sp : stackPtr t = stackPtr s - 8 - 8
  saved : memLoad t.external (stackPtr t) 64 = gpr s 5
  ret : memLoad t.external (stackPtr t + 8) 64 = pcAt 0x1b61

structure GuardedStat (r : KernelRun) (k n : Nat) : Prop where
  enter : ∀ {s : CPU} {f : Frame} {a : Action}, Entry s f a → a.tool = .stat → ∃ t, Trap s t
  arguments : ∀ {s t : CPU} {f : Frame} {a : Action} {i j : Nat},
    Trap s t → Entry s f a → Paths r k n → ToolIO.Accepted r k j i f a →
    Sample r j 1 t → Call large r.state 1 j → j < k+n →
    ToolIO.Arguments (r.state j) 1 (.stat (work a.first))
  returned : ∀ {s t u : CPU} {f : Frame} {a : Action} {e : ResultIO.Event},
    Trap s t → Entry s f a → Kernel.Spec.Guarantees.ProcessView.Files.History large r.state k (k+n) →
    ToolIO.Arguments (r.state e.issue) 1 (.stat (work a.first)) →
    Resume r k n e t u 0x225d →
    ∃ v, ProcessResults.Route u v ∧ ProcessTools.Path OffGate u v ∧
      ProcessResults.Stat.Returned r k a e s v

variable {r : KernelRun} {j : Nat} {s t : CPU}

theorem Trap.fileNumber (h : Trap s t) (here : Sample r j 1 t) :
    ToolIO.FileNumber (r.state j) 1 := by
  left
  rw [here.rax,h.nr]
  decide

end JobChannel.HTTPS.Agent.WorkStat
