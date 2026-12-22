import Harness.Proofs.ProcessTransportCursorVisit

set_option autoImplicit false

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open Kernel.Spec.Guarantees.ProcessView
open _root_.Harness.Spec.Runtime (large)

def PostCalls (r : KernelRun) (start stop : Nat) : Prop :=
  ∀ j, start ≤ j → j < stop → Call large r.state 0 j →
    nr r.state j ∈ [32, 33, 34, 35]

end JobChannel.HTTPS.Agent.ServiceElf.Transport

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.PostCalls
open Kernel.Spec.Guarantees.ProcessView
open _root_.Harness.Spec.Runtime (large)

variable {r : KernelRun} {i j l m : Nat}

theorem empty : PostCalls r i i := fun _ lo hi => by omega

theorem append (h : PostCalls r i j) (more : PostCalls r j l) : PostCalls r i l := by
  intro m lo hi
  rcases Nat.lt_or_ge m j with early | late
  · exact h m lo early
  · exact more m late hi

theorem restrict (h : PostCalls r i m) (lo : i ≤ j) (hi : l ≤ m) : PostCalls r j l :=
  fun x jx xl => h x (Nat.le_trans lo jx) (Nat.lt_of_lt_of_le xl hi)

theorem away (h : PostCalls r i j) (gap : Away r.state 0 j l)
    (allowed : Call large r.state 0 j → nr r.state j ∈ [32, 33, 34, 35]) :
    PostCalls r i l := by
  apply h.append
  intro x lo hi call
  rcases Nat.eq_or_lt_of_le lo with rfl | later
  · exact allowed call
  · exact (gap x later hi ⟨call.1,call.2.1⟩).elim

theorem ordinary (h : PostCalls r i j) (after : User r.state (j+1) 0) :
    PostCalls r i (j+1) := by
  apply h.away (fun _ lo hi => by omega)
  intro call
  have user := after.1
  rw [call.2.2.1] at user
  contradiction

theorem noRead (h : PostCalls r i l) :
    ∀ j, i ≤ j → j < l → Call large r.state 0 j → nr r.state j ≠ 0 ∧ nr r.state j ≠ 2 := by
  intro j lo hi call
  have ok := h j lo hi call
  constructor <;> intro bad <;> rw [bad] at ok <;> revert ok <;> decide

end JobChannel.HTTPS.Agent.ServiceElf.Transport.PostCalls
