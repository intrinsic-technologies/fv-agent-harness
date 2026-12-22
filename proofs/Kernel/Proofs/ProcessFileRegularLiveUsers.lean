import Kernel.Proofs.ProcessFileRegularLiveBoot
import Kernel.Proofs.ProcessFileRegularLiveCalls
import Kernel.Proofs.ProcessFileRegularLiveSchedule
import Kernel.Proofs.ProcessFileRegularLiveWalkPlan
import Kernel.Proofs.ProcessFileRegularLiveEditMkdir
import Kernel.Proofs.ProcessFileRegularLiveEditRmdir
import Kernel.Proofs.ProcessFileRegularLiveRename
import Kernel.Proofs.ProcessFileRegularVisits

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFiles.Regular.Holders
open X86 X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000

theorem parentsAtUser : AtUser Parents := by
  intro world env signals initial tick boot covered user
  have run := parentContinuations
  refine Regular.atUser (P := Parents) startParents framedParents ?_ (parentFaults run.fault)
    boot covered user
  intro w e sig b j i n ip l ent call _ cov next old
  by_cases edit : (regRax (traceWith e sig b j).cpu).toNat ∈ [12,13,15]
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at edit
    rcases edit with h | h | h
    · exact mkdirParents livePlan run.answer ent call h cov next old
    · exact rmdirParents livePlan run.answer ent call h cov next old
    exact renameParents livePlan run.answer ent call h cov next old
  exact otherParents run ent call edit cov next old

end Kernel.Proofs.Direct.ProcessFiles.Regular.Holders
