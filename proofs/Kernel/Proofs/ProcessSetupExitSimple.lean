import Kernel.Proofs.SetupPathFramed
import Kernel.Proofs.ProcessSetupExitSpec
import Kernel.Proofs.ProcessSwitchSimple

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessSetup.Exit
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open SlotModel.SysTransition.History (framedPidAnswer framedAnswerPlan)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 420000

theorem pid : ServiceCase (fun nr => nr = 31) := by
  intro w e sig b k j l n ip h call num
  have nr : regRax (traceWith e sig b j).cpu = 31 := BitVec.eq_of_toNat_eq (by simpa using num)
  obtain ⟨_,sz,plan⟩ := framedPidAnswer call
    fun ent => framedAnswerPlan ent call.env (SlotModel.SysTransition.GetpidRow.Framed.getpidAnswer ent.origin nr)
  exact framedService h call (by omega) plan

theorem unknown : ServiceCase (fun nr => 37 ≤ nr) := by
  intro w e sig b k j l n ip h call num
  obtain ⟨_,_,_,pos,_,plan⟩ := SlotModel.SysTransition.History.VisitRefusal.refusalPlan call (.inl num)
  exact framedService h call pos plan

end Kernel.Proofs.Direct.ProcessSetup.Exit
