import Kernel.Proofs.ProcessFileRegularLiveSimple
import Kernel.Proofs.ProcessFileRegularLiveOpen
import Kernel.Proofs.ProcessFileRegularLiveChdir
import Kernel.Proofs.ProcessFileRegularLiveEditUnlink
import Kernel.Proofs.ProcessFileRegularLiveIORows
import Kernel.Proofs.ProcessFileRegularLiveProcesses

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFiles.Regular.Holders
open X86 X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 950000

theorem otherParents (run : Continuations Parents) :
    CallRow Parents (fun nr => nr ∉ [12,13,15]) := by
  intro w e sig b j i n ip l ent call other cov next old
  let nr := (regRax (traceWith e sig b j).cpu).toNat
  by_cases high : 37 ≤ nr
  · exact simpleParents run ent call (.inr high) cov next old
  have cases37 : ∀ r : Fin 37,
      r.val ∈ [0,1,2,3,8,10,11] ∨ r.val = 4 ∨ r.val = 14 ∨ r.val = 16 ∨
      r.val ∈ [22,23,24,25,26,30] ∨
      r.val ∈ [5,6,7,9,17,18,19,20,21,27,28,29,31,32,33,34,35,36] ∨
      r.val ∈ [12,13,15] := by decide +kernel
  rcases cases37 ⟨nr,by omega⟩ with h | h | h | h | h | h | h
  · exact ioParents run ent call h cov next old
  · exact openParents run.answer ent call h cov next old
  · exact unlinkParents run.answer ent call h cov next old
  · exact chdirParents run.answer ent call h cov next old
  · exact processParents run ent call h cov next old
  · exact simpleParents run ent call (.inl h) cov next old
  exact (other h).elim

end Kernel.Proofs.Direct.ProcessFiles.Regular.Holders
