import Harness.Proofs.ProcessWorkOpenParent
import Harness.Proofs.ProcessWorkOpenClosedSpec
import Harness.Proofs.ProcessWorkOpenSteps
import Harness.Proofs.ProcessWorkspacePrefixSpec
import Kernel.Proofs.ProcessDescriptorsResumeSpec

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000
namespace Harness.Proofs.ProcessWorkspace
open JobChannel.HTTPS.Agent Harness.Spec.Runtime
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView
open Kernel.Proofs.Direct

abbrev OpenSupport.DescriptorResume := ProcessDescriptors.DescriptorResume

variable {r : KernelRun} {k n : Nat}

theorem descriptorResume (cov : r.Covered (k+n))
    (resume : OpenSupport.DescriptorResume) : DescriptorResume r k n := by
  intro j t l _ lt hi call code app next d
  have boot : Booted pin r.world r.env r.initial := by rw [pin_eq_pinned]; exact r.boot
  have issued : Call pin r.state 1 j := by rw [pin_eq_pinned]; exact call
  exact resume boot (cov.mono hi) issued code app next lt d

theorem physicalVacancy (kernel : Kernel) (cov : r.Covered (k+n))
    (first : FirstUser r.state k) (history : Files.History large r.state k (k+n))
    (resume : DescriptorResume r k n) (frame : OpenSupport.ToolsFrame)
    (close : OpenSupport.CloseApplied) (failed : OpenSupport.FailedPipe)
    (parent : ProcessTools.ParentClasses r k n) (closed : ScratchClose r k n)
    (opens : OpenClosed r k n) (pipes : PipeClosed r k n) :
    AllocationVacancy r k n :=
  allocationVacancy kernel cov first (scratchSteps cov first history resume frame close failed)
    (scratchCalls kernel cov first parent closed) opens pipes

theorem physicalPrefix (kernel : Kernel)
    (history : AfterStart fun r k n => Files.History large r.state k (k+n))
    (resume : OpenSupport.DescriptorResume) (frame : OpenSupport.ToolsFrame)
    (close : OpenSupport.CloseApplied) (failed : OpenSupport.FailedPipe)
    (parent : ForPrefix ProcessTools.ParentClasses) (closed : ForPrefix ScratchClose) :
    ForPrefix fun r k n => OpenClosed r k n → PipeClosed r k n → AllocationVacancy r k n := by
  intro r ed pinned k n first cov prior two
  exact physicalVacancy kernel cov first (history r ed pinned k n first cov)
    (descriptorResume cov resume) frame close failed
    (parent r ed pinned k n first cov prior two) (closed r ed pinned k n first cov prior two)

end Harness.Proofs.ProcessWorkspace
