import Harness.Proofs.ProcessServiceCallsPost

set_option autoImplicit false

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open Kernel.Spec.Guarantees.ProcessView
open _root_.Harness.Spec.Runtime (large)

def PostCallsExit (r : KernelRun) (start stop : Nat) : Prop :=
  ∀ j, start ≤ j → j < stop → Call large r.state 0 j →
    nr r.state j ∈ [25, 32, 33, 34, 35]

end JobChannel.HTTPS.Agent.ServiceElf.Transport

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.PostCallsExit
open Kernel.Spec.Guarantees.ProcessView
open _root_.Harness.Spec.Runtime (large)
variable {r : KernelRun} {i j l : Nat}

theorem ofLive (h : PostCalls r i j) : PostCallsExit r i j :=
  fun x lo hi call => List.mem_cons.mpr (.inr (h x lo hi call))

theorem noRead (h : PostCallsExit r i l) :
    ∀ j, i ≤ j → j < l → Call large r.state 0 j → nr r.state j ≠ 0 ∧ nr r.state j ≠ 2 := by
  intro j lo hi call
  have ok := h j lo hi call
  constructor <;> intro bad <;> rw [bad] at ok <;> revert ok <;> decide

theorem noWrite (h : PostCallsExit r i l) :
    ∀ j, i ≤ j → j < l → Call large r.state 0 j → nr r.state j ≠ 1 ∧ nr r.state j ≠ 3 := by
  intro j lo hi call
  have ok := h j lo hi call
  constructor <;> intro bad <;> rw [bad] at ok <;> revert ok <;> decide

end JobChannel.HTTPS.Agent.ServiceElf.Transport.PostCallsExit
