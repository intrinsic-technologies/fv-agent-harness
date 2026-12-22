import Harness.Proofs.Controller.FirstCode
import Harness.Spec.Channel.Harness.Transcript
import Harness.Spec.Agent.ControllerConfig

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 8192
namespace JobChannel.Controller

open _root_.JobChannel.Harness

private theorem spaceLength (n : Nat) :
    (escape (List.replicate n 32)).length = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ,escape,List.flatMap_cons,List.length_append]
    change 1 + (escape (List.replicate n 32)).length = n + 1
    omega

theorem TaskText.escaped {n : Nat} (t : TaskText n) : (escape t.padded).length = n := by
  rw [TaskText.padded,escape,List.flatMap_append,List.length_append]
  change (escape t.bytes).length + (escape (List.replicate (n-(escape t.bytes).length) 32)).length = n
  rw [spaceLength,Nat.add_sub_of_le t.fits]

theorem lengths (ed : Edition) : (owner ed).start.length = ed.length ∧
    (owner ed).last.length = suffixLength := by
  constructor
  · simp only [owner,Config.start,quoted,List.length_append]
    cases ed <;> simp only [task, TaskText.escaped, Edition.length] <;> decide +kernel
  · rfl

end JobChannel.Controller
