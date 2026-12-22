import Kernel.Proofs.ProcessFilesRenameBody
import Kernel.Proofs.ProcessFileRegularDispatch

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFiles
open X86 X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
set_option autoImplicit false

theorem renameRow {P : Ram → Prop} (plan : ProcessPath.Plan)
    (denied : Regular.DenialRow P) (scalar : Regular.ScalarRow P)
    (step : Regular.AtResult P RenameAt) : Regular.CallRow P (fun nr => nr = 15) := by
  intro w e sig b j i n ip l ent call nr cov next old
  by_cases cap : ProcessRun.field (traceWith e sig b j) i ProcessRun.lm.procFsCapOff = 0
  · exact denied ent call (by rw [nr]; unfold CheckedNumber; decide) cap cov next old
  obtain ⟨t,le,_,out⟩ := renameResult plan ent call nr cap next.order (.inl next.user)
  exact scalar ent call cov next le out.1 out.2.1 out.2.2.1 (step ent call out old)

end Kernel.Proofs.Direct.ProcessFiles
