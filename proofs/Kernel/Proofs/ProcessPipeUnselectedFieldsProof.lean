import Kernel.Proofs.ProcessPipeUnselectedFields
import Kernel.Proofs.BlockFrameCommons
import Kernel.Proofs.BlockFrameSelection
import Kernel.Proofs.PipeRetryEntry

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessPipeCall
open Kernel.Spec.Execution
set_option autoImplicit false
set_option maxRecDepth 8192

theorem retryFields (live : PipeRetry.BlockedLive) (retained : BlockFrame.AtRetry) :
    RetryFields := by
  intro w e sig b u ret idle first n flag d x t a j ip h
  dsimp only
  intro jd away num saved
  obtain ⟨call,_,args,_⟩ := PipeRetry.physicalArguments h jd saved
  have same := retained h jd ⟨⟨call.1,call.2.1⟩,num,away,live h jd saved⟩
  have sim := ProcessBoundary.replay (sig := sig) h.facts.boot
  have actual := (sim.state (sim.covered.mpr h.facts.covered)).trans h.facts.actual
  refine ⟨args.fd,?_⟩
  rw [← actual]
  refine ⟨same.slot,?_⟩
  intro f o bound
  exact same.row (d := f) (o := o) ((same.slot f).symm.trans bound)

theorem RetryFields.proved : RetryFields :=
  retryFields PipeRetry.blockedLive BlockFrame.atRetry

end Kernel.Proofs.Direct.ProcessPipeCall
