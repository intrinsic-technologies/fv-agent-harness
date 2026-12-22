import Harness.Proofs.ProcessWorkVisitsResumeSpec

set_option autoImplicit false
namespace Harness.Proofs.ProcessWorkspace
open Harness.Spec.Runtime Harness.Spec.Headline
open JobChannel.HTTPS.Agent JobChannel.Harness
open JobChannel.HTTPS.Agent.ToolsShared (CPU)
open Kernel.Spec.Guarantees.ProcessView (Call)

def Epilogues (r : KernelRun) (k n i : Nat) (f : Frame) (a : Tools.Action)
    (start : Nat) (origin : CPU) : Prop :=
  a.tool ≠ .run → ∀ {es j s result}, start ≤ j → j ≤ k+n →
    ProcessTools.Active r j 1 s → ProcessResults.Past r k j i f es →
    ToolIO.Accepted r k j i f a → ProcessResults.Output origin s result →
    ∀ h, j ≤ h → h < k+n → Call large r.state 1 h → ToolIO.FileNumber (r.state h) 1 →
      (ToolIO.frames r k (h-k)).length ≠ i+1

def Entries (r : KernelRun) (k n : Nat) : Prop :=
  ∀ i f a, (ToolIO.frames r k n)[i]? = some f → Tools.prepare f = some a →
    (i+1 < (ToolIO.frames r k n).length ∨
      ∃ h, k ≤ h ∧ h < k+n ∧ (ToolIO.frames r k (h-k)).length = i+1 ∧
        Call large r.state 1 h ∧ ToolIO.FileNumber (r.state h) 1) →
    ∃ j s, j ≤ k+n ∧ ProcessTools.Active r j 1 s ∧ ProcessResults.Past r k j i f [] ∧
      ToolIO.Accepted r k j i f a ∧ ProcessResults.Entry s f a ∧ Epilogues r k n i f a j s

end Harness.Proofs.ProcessWorkspace
