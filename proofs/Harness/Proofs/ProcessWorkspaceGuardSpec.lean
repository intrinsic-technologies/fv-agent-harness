import Harness.Proofs.ProcessToolsRunSession
import Harness.Proofs.ProcessWorkVisitsResume
import Harness.Proofs.ProcessToolsVisits

set_option autoImplicit false

namespace Harness.Proofs.ProcessWorkspace.Guard
open Harness.Spec.Runtime Harness.Spec.Headline
open JobChannel.HTTPS.Agent JobChannel.Harness
open JobChannel.HTTPS.Agent.ToolsShared (CPU)
open Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.ProcessView (Call User)
open ProcessResults (Past Request Entry Output)
open ProcessTools (Active OffGate Issued SafeRequest RunCondition Follows GuardedBody RunBody ArgvWords)

def Record (r : KernelRun) (k n i : Nat) (f : Frame) (a : Tools.Action)
    (origin : CPU) (P : RunCondition) (h : Nat) : Prop :=
  ∃ es s pc, Active r h 1 s ∧ Past r k h i f es ∧ ToolIO.Accepted r k h i f a ∧
    Request s pc ∧ Issued r 1 h s ∧ SafeRequest r h a ∧
      (a.tool = .run → P r k n i f a origin es h s)

def History (r : KernelRun) (k n i : Nat) (f : Frame) (a : Tools.Action)
    (origin : CPU) (P : RunCondition) (j stop : Nat) : Prop :=
  ∀ h, j ≤ h → h < stop → h < k+n → Call large r.state 1 h →
    Record r k n i f a origin P h

def Inside (r : KernelRun) (k n i : Nat) (f : Frame) (a : Tools.Action)
    (origin : CPU) (P : RunCondition) (j u : Nat) : Prop :=
  ∃ es s, Active r u 1 s ∧ OffGate s ∧ Past r k u i f es ∧ ToolIO.Accepted r k u i f a ∧
    History r k n i f a origin P j (u+1)

def Reached (r : KernelRun) (k n i : Nat) (f : Frame) (a : Tools.Action)
    (origin : CPU) (P : RunCondition) (j u : Nat) : Prop :=
  Inside r k n i f a origin P j u ∨
    ∃ l es t result, j ≤ l ∧ l ≤ u ∧ Active r l 1 t ∧ Past r k l i f es ∧
      ToolIO.Accepted r k l i f a ∧ Output origin t result ∧
      History r k n i f a origin P j l

def Simulation : Prop :=
  ∀ {P : RunCondition} {r : KernelRun} {k n i : Nat} {f : Frame} {a : Tools.Action}
    {origin : CPU} {j u : Nat},
    Kernel → r.Covered (k+n) → ToolsView r k n →
    Follows r k n 1 → (∀ tool, tool ≠ .run → GuardedBody r k n tool) → RunBody P r k n →
    j ≤ u → u ≤ k+n → User r.state u 1 → Active r j 1 origin →
    Past r k j i f [] → ToolIO.Accepted r k j i f a → Entry origin f a →
    ArgvWords origin.external → Reached r k n i f a origin P j u

end Harness.Proofs.ProcessWorkspace.Guard
