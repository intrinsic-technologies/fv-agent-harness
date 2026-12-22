import Harness.Proofs.ChildCreatePendingSpec
import Harness.Proofs.ProcessCut
import Kernel.Proofs.ChildCreateWorker
import Harness.Proofs.ProcessPinned

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000
set_option backward.isDefEq.lazyWhnfCore true
namespace Harness.Proofs.ProcessDisclosure.Capture
open Harness.Spec.Headline Harness.Spec.Headline.ResultIO
open Kernel.Spec.Guarantees Kernel.Proofs.Direct Kernel.Proofs.Direct.ChildCreate
open JobChannel.HTTPS.Agent

theorem pendingRetention (frame : WorkerHistory) (close : CloseOther) :
    AtCuts PendingRetention := by
  intro r ed run t cov
  dsimp only [PendingRetention]
  intro first row j write visit _pipe _free made high user low
  have hb : Booted pin r.world r.env r.initial := by rw [pin_eq_pinned]; exact r.boot
  have bound := (ProcessCut.start r t).1
  have through : r.Covered j := cov.mono (show j ≤ t by omega)
  have start := visit.2.2.1.stop
  cases write
  · intro allowed
    refine ChildCreate.keep (f := 2) (row := row) (write := false) frame close hb
      through start low user ?_ made.2.2.2.2.1
    intro h lo hi call
    rw [pin_eq_pinned] at call
    exact allowed h lo hi call
  · intro allowed
    refine ChildCreate.keep (f := 3) (row := row) (write := true) frame close hb
      through start low user ?_ made.2.2.2.2.2
    intro h lo hi call
    rw [pin_eq_pinned] at call
    exact allowed h lo hi call

theorem slotRetention (frame : WorkerHistory) (close : CloseOther) : AtCuts SlotRetention :=
  fun r ed run t cov => (pendingRetention frame close r ed run t cov).slots

end Harness.Proofs.ProcessDisclosure.Capture
