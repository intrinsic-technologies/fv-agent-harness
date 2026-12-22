import Kernel.Proofs.ProcessSetupInitialService
import Kernel.Proofs.SlotAnswerFramed

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessSetup
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open SlotModel.SysTransition (IssuedCall PidStep)
set_option autoImplicit false

def ServicePath : Prop :=
  ServiceCase (fun nr => nr = 4 ∨ 8 ≤ nr ∧ nr ≤ 17)

def FramedService : Prop :=
  ∀ {w e sig b k j l n ip cost m r}, ServiceAt w e sig b k j l →
    IssuedCall w e sig b j 0 n ip → 0 < cost →
    Resume.PlanCost e sig (SlotModel.SysTransition.Driver.Framed.Prefix w e sig) cost
      (j+1) (traceWith e sig b (j+1)) (fun t d =>
        Span e sig (PidStep w e sig) (j+1) (traceWith e sig b (j+1)) t d ∧
        j+1+cost ≤ t ∧ ∃ u a,
          SlotModel.SysTransition.History.Scheduled w e sig b j 0 ip u a m r t d) →
    ServiceCut w e sig b j l

end Kernel.Proofs.Direct.ProcessSetup
