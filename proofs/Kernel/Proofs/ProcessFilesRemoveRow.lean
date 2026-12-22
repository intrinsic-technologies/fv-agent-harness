import Kernel.Proofs.ProcessFilesRemoveRowSpec

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFiles.Regular
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Proofs.Checked.Execution
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

theorem removeRow : RemoveRow := by
  intro P plan denied scalar preserve w e sig b j i n ip l ent call nr cov next old
  by_cases cap : ProcessRun.field (traceWith e sig b j) i ProcessRun.lm.procFsCapOff = 0
  · exact denied ent call (by rw [nr]; unfold CheckedNumber; decide) cap cov next old
  obtain ⟨t,le,_,stop⟩ := removeResult plan ent call nr cap next.order (.inl next.user)
  exact scalar ent call cov next le stop.1 stop.2.1 stop.2.2.1 (preserve ent call stop old)

end Kernel.Proofs.Direct.ProcessFiles.Regular
