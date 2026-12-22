import Kernel.Proofs.ProcessSetupInitialLanding

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessSetup
open X86 X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Proofs.Checked.Execution
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 450000

theorem readyAtFirstCallOf
    (path : ServiceCase (fun nr => nr = 4 ∨ 8 ≤ nr ∧ nr ≤ 17))
    (scalar : ServiceCase (fun nr => nr ≤ 1 ∨ (5 ≤ nr ∧ nr ≤ 7) ∨ (27 ≤ nr ∧ nr ≤ 29)))
    (vector : ServiceCase (fun nr => nr = 2 ∨ nr = 3 ∨ nr = 24 ∨ nr = 30))
    (vm : ServiceCase (fun nr => 18 ≤ nr ∧ nr ≤ 23))
    (exit : ServiceCase (fun nr => nr = 25 ∨ nr = 26 ∨ 31 ≤ nr))
    (trap : ServiceTrap) : ReadyAtFirstCall := by
  refine readyOfSchedule ?_ trap scheduleTools
  intro w e sig b k j l n ip h call _
  let nr := (regRax (traceWith e sig b j).cpu).toNat
  by_cases a : nr = 4 ∨ 8 ≤ nr ∧ nr ≤ 17
  · exact path h call a
  by_cases b' : nr ≤ 1 ∨ (5 ≤ nr ∧ nr ≤ 7) ∨ (27 ≤ nr ∧ nr ≤ 29)
  · exact scalar h call b'
  by_cases c : nr = 2 ∨ nr = 3 ∨ nr = 24 ∨ nr = 30
  · exact vector h call c
  by_cases d : 18 ≤ nr ∧ nr ≤ 23
  · exact vm h call d
  exact exit h call (show nr = 25 ∨ nr = 26 ∨ 31 ≤ nr by omega)

end Kernel.Proofs.Direct.ProcessSetup
