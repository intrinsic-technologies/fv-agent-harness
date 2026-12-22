import Harness.Proofs.ProcessWorkspaceSpec
import Harness.Proofs.ProcessResultsCommand
import Harness.Proofs.ProcessToolsSample

set_option autoImplicit false

namespace Harness.Proofs.ProcessWorkspace
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open JobChannel.HTTPS.Agent JobChannel.Harness Harness.Spec.Headline Harness.Spec.Runtime
open JobChannel.HTTPS.Agent.ToolsShared (CPU)
open ProcessResults (Live Entry Past Route Request Resume)
open Kernel.Spec.Guarantees.ProcessView (BytesAt Call)

def eventRows (es : List ResultIO.Event) : List Row :=
  es.map fun e => (e.issue, 1)

def Stopped (r : KernelRun) (k n i : Nat) (xs : List Row) : Prop :=
  rows r k n (i+1) = xs ∧ ¬ (i+1 < (ToolIO.frames r k n).length)

structure Session (r : KernelRun) (k n i : Nat) (f : Frame) (a : Tools.Action)
    (live : Live) (origin : CPU) : Prop where
  past : ∀ {es j s}, live es j s → Past r k j i f es
  accepted : ∀ {es j s}, live es j s → ToolIO.Accepted r k j i f a
  bound : ∀ {es j s}, live es j s → j ≤ k+n
  here : ∀ {es j s}, live es j s → ProcessTools.Sample r j 1 s
  route : ∀ {es j s t}, live es j s → Route s t →
    Stopped r k n i (eventRows es) ∨ ∃ l, j ≤ l ∧ live es l t
  resume : ∀ {es j s pc}, live es j s → Request s pc →
    (∀ h, j ≤ h → h < k+n → live es h s → Call large r.state 1 h →
      ToolIO.FileNumber (r.state h) 1) →
    Stopped r k n i (eventRows es) ∨
    ∃ h, j ≤ h ∧ h < k+n ∧ live es h s ∧ Call large r.state 1 h ∧
      (Stopped r k n i (eventRows es ++ [(h,1)]) ∨
        ∃ l t, Resume r k n ⟨h,l⟩ s t pc ∧ live (es ++ [⟨h,l⟩]) l t)
  finish : ∀ {es j s result}, live es j s → ProcessResults.Output origin s result →
    rows r k n (i+1) = eventRows es

def DirectVisits (r : KernelRun) (k n : Nat) : Prop :=
  ∀ i f a, (ToolIO.frames r k n)[i]? = some f → Tools.prepare f = some a →
    a.tool ≠ .run → Stopped r k n i [] ∨
      ∃ live j s, Session r k n i f a live s ∧ live [] j s ∧ Entry s f a

structure Paths (r : KernelRun) (k n : Nat) : Prop where
  first : ∀ {i f a j}, ToolIO.Accepted r k j i f a → Call large r.state 1 j → j < k+n →
    BytesAt (r.state j) 1 ToolIO.firstPathBuffer (Harness.Spec.ToolsArgs.outputs a).first →
    ToolIO.WorkPath (r.state j) 1 ToolIO.firstPathBuffer (Workspace.work a.first)
  second : ∀ {i f a j q}, ToolIO.Accepted r k j i f a → Call large r.state 1 j → j < k+n →
    a.second = some q →
    BytesAt (r.state j) 1 ToolIO.secondPathBuffer (Harness.Spec.ToolsArgs.outputs a).second →
    ToolIO.WorkPath (r.state j) 1 ToolIO.secondPathBuffer (Workspace.work q)

end Harness.Proofs.ProcessWorkspace
