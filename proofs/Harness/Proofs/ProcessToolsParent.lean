import Harness.Proofs.ProcessToolsIssue
import Harness.Proofs.ProcessToolsAccepted

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 1300000
set_option maxRecDepth 16384

namespace JobChannel.HTTPS.Agent.ProcessTools
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.ProcessView (Call nr)
open Harness.Spec.Headline Harness.Spec.Runtime ToolsShared
open _root_.JobChannel.Harness (Frame)
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

variable {r : KernelRun} {k n j : Nat} {s : CPU}

def RunAt (r : KernelRun) (k j : Nat) : Prop :=
  ∃ i f a, ToolIO.Accepted r k j i f a ∧ a.tool = .run

inductive ParentCall (r : KernelRun) (k j : Nat) : Prop
  | ordinary (allowed : nr r.state j ∈ [0,1,4,5,8,10,11,12,15,24,25,30])
      (net : ToolIO.NoNetwork (r.state j) 1)
  | pipe (number : nr r.state j = 27) (run : RunAt r k j)
      (flags : (r.state j).cpu.GPR[6] = 0)
  | fork (number : nr r.state j = 22) (run : RunAt r k j)
      {s : CPU} (start : Active r j 1 s) (issue : Issued r 1 j s)
      (pc : s.RIP = pcAt 0x1c56)

def ParentClasses (r : KernelRun) (k n : Nat) : Prop :=
  ∀ j, k ≤ j → j < k+n → Call large r.state 1 j → ParentCall r k j

theorem ParentCall.noRebinding (h : ParentCall r k j) :
    nr r.state j ∉ [23,28,29] := by
  cases h with
  | ordinary allowed _ =>
    exact (by decide : ∀ i ∈ ([0,1,4,5,8,10,11,12,15,24,25,30] : List Nat),
      i ∉ [23,28,29]) _ allowed
  | pipe eq _ _ => rw [eq]; decide
  | fork eq _ _ _ _ => rw [eq]; decide

private theorem noNetOfNumber (ok : nr r.state j ∈ [22,27]) :
    ToolIO.NoNetwork (r.state j) 1 := by
  have bound : ∀ x ∈ ([22,27] : List Nat), x ≠ 34 ∧ x ≠ 35 ∧ x ≠ 30 := by decide
  obtain ⟨a,b,c⟩ := bound _ ok
  unfold Kernel.Spec.Guarantees.ProcessView.nr at a b c
  exact ⟨fun h => a (by rw [h]; rfl),fun h => b (by rw [h]; rfl),
    fun h => (c (by rw [h]; rfl)).elim⟩

theorem ParentCall.noNetwork (h : ParentCall r k j) :
    ToolIO.NoNetwork (r.state j) 1 := by
  cases h with
  | ordinary _ net => exact net
  | pipe eq _ _ => exact noNetOfNumber (by rw [eq]; decide)
  | fork eq _ _ _ _ => exact noNetOfNumber (by rw [eq]; decide)

theorem ParentCall.running (h : ParentCall r k j) (which : nr r.state j ∈ [22,27]) :
    RunAt r k j := by
  cases h with
  | ordinary allowed _ =>
    exact ((by decide : ∀ i ∈ ([22,27] : List Nat),
      i ∉ [0,1,4,5,8,10,11,12,15,24,25,30]) _ which allowed).elim
  | pipe _ run _ => exact run
  | fork _ run _ _ _ => exact run

end JobChannel.HTTPS.Agent.ProcessTools
