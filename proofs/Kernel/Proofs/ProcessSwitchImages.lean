import Kernel.Proofs.ProcessSwitchImageFault
import Kernel.Proofs.ProcessSwitchImageExit
import Kernel.Proofs.ProcessSwitchImageKill
import Kernel.Proofs.ProcessSwitchNextChoice

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessSwitch
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 660000
set_option pp.structureInstances false

theorem imageCuts
    (scalar : ImageCalls (fun n => n < 2))
    (vector : ImageCalls (fun n => n = 2 ∨ n = 3))
    (paths : ImageCalls (fun n => n = 4 ∨ 8 ≤ n ∧ n ≤ 17))
    (fd : ImageCalls (fun n => (5 ≤ n ∧ n ≤ 7) ∨ (27 ≤ n ∧ n ≤ 29)))
    (vm : ImageCalls (fun n => (18 ≤ n ∧ n ≤ 21) ∨ n = 23))
    (wait : ImageCalls (fun n => n = 24 ∨ n = 30))
    (net : ImageCalls (fun n => 32 ≤ n ∧ n ≤ 36)) :
    ImageCuts := by
  rintro w e sig b i k v l ⟨entry,route⟩ ne lt cov user alive
  rcases route with ⟨n,ip,call⟩ | trap
  · let r := ProcessView.nr (traceWith e sig b) k
    have cases : r < 2 ∨ (r = 2 ∨ r = 3) ∨ (r = 4 ∨ 8 ≤ r ∧ r ≤ 17) ∨
        ((5 ≤ r ∧ r ≤ 7) ∨ (27 ≤ r ∧ r ≤ 29)) ∨ ((18 ≤ r ∧ r ≤ 21) ∨ r = 23) ∨
        (r = 24 ∨ r = 30) ∨ (32 ≤ r ∧ r ≤ 36) ∨ r = 22 ∨ r = 25 ∨ r = 26 ∨
        r = 31 ∨ 37 ≤ r := by omega
    rcases cases with h|h|h|h|h|h|h|h|h|h|h|h
    · exact scalar entry call h ne lt cov user alive
    · exact vector entry call h ne lt cov user alive
    · exact paths entry call h ne lt cov user alive
    · exact fd entry call h ne lt cov user alive
    · exact vm entry call h ne lt cov user alive
    · exact wait entry call h ne lt cov user alive
    · exact net entry call h ne lt cov user alive
    · exact forkImage entry call h ne lt cov user alive
    · exact exitImage entry call h ne lt cov user alive
    · exact SlotModel.ProcessKill.killImage entry call h ne lt cov user alive
    · exact getpidImage entry call h ne lt cov user alive
    exact refusedImage entry call (.inl h) ne lt user
  exact faultImage entry trap ne (alive k (Nat.le_refl _) (Nat.le_of_lt lt)) lt user

end Kernel.Proofs.Direct.ProcessSwitch
