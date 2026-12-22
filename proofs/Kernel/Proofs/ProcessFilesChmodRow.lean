import Kernel.Proofs.ProcessFilesChmodRowSpec
import Kernel.Proofs.ProcessFileRegularDenial
import Kernel.Proofs.ProcessFileRegularScalar

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFiles.Regular
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Proofs.Checked.Execution
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 450000

theorem chmodRowOf {P : Ram → Prop} (denied : DenialRow P) (scalar : ScalarRow P)
    (step : AtResult P ChmodStop) : CallRow P (fun nr => nr = 10) := by
  intro w e sig b j i n ip l ent call nr cov next old
  by_cases cap : ProcessRun.field (traceWith e sig b j) i ProcessRun.lm.procFsCapOff = 0
  · exact denied ent call (by rw [nr]; unfold CheckedNumber; decide) cap cov next old
  obtain ⟨t,le,_,atT⟩ := chmodResult ent call nr cap chmodSigned next.order (.inl next.user)
  exact scalar ent call cov next le atT.1 atT.2.1 atT.2.2.1 (step ent call atT old)

end Kernel.Proofs.Direct.ProcessFiles.Regular
