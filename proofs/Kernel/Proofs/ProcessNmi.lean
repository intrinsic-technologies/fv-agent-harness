import Kernel.Spec.Guarantees.ProcessView.Steps
import Kernel.Proofs.RunNmiAtUser
import Kernel.Proofs.CheckedRefinement
import Kernel.Proofs.UserStateMapped

variable [Kernel.Proofs.NetworkConfig]

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true

namespace Kernel.Proofs.Direct.RunNmi.UserRoundTrip
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.PageTable

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y z : PlatformState} {i : Fin 16} {k l : Nat} {o r : StepObs}

theorem unchanged (h : UserRoundTrip i w e sig k x y z o r) (v : Fin 16) :
    ProcessView.Unchanged v x z := by
  have table : Frame (c6iMetalLayout.slotTables v).contains x.cpu.external z.cpu.external :=
    h.frameInputs.mono fun _ hp => Direct.Inputs.tables (UserState.PageReads.slot hp).1
  refine ⟨table,?_,?_⟩
  · intro a wr pa
    have old : Frame (c6iMetalLayout.slotTables v).contains z.cpu.external x.cpu.external :=
      fun q hp => (table q hp).symm
    have walk : walkUserVa x.cpu.external (c6iMetalLayout.slotPml4 v) a =
        walkUserVa z.cpu.external (c6iMetalLayout.slotPml4 v) a :=
      (h.post.slot.image.slots v).holds.walk_frame old _ _ _ _
    unfold userByteAddress
    rw [walk]
  · intro p hp _
    apply h.trip.restore.frame p
    refine ⟨?_,fun hit => RunSecurity.nic_outside_slot h.arrival.world
      (nicAsyncDmaMemory_subset_nicMemory h.arrival.world.1.nicMmioBaseValid hit) v hp⟩
    have high := Nat.le_trans (c6iMetalLayout_slotBounds v).1 hp.1
    rw [InterruptFrame.inside]
    omega

theorem processResume (h : UserRoundTrip i w e sig k x y z o r)
    (sim : Refinement.Match e sig b) (cov : CoveredPrefix e sig b k)
    (atK : traceWith e sig b k = x) (next : ProcessView.Next (traceWith e sig b) i k l) :
    ProcessView.Resume pin e sig b i k l := by
  have checked := (sim.state cov).symm.trans atK
  obtain ⟨after,_,dy,dz,_⟩ := h.trip.actual checked (sim.covered.mp cov)
  have step := (sim.state (sim.covered.mpr (after.mono (Nat.le_succ (k+1))))).trans dy
  have back := (sim.state (sim.covered.mpr after)).trans dz
  have again : ProcessView.User (traceWith e sig b) (k+2) i := by
    unfold ProcessView.User
    rw [back]
    exact ⟨h.post.slot.user.cpl,h.post.slot.active⟩
  have order := next.order
  have bound : l ≤ k+2 :=
    Nat.le_of_not_lt (fun lt => next.away (k+2) (by omega) lt again)
  rcases (show l = k+1 ∨ l = k+2 by omega) with eq | eq
  · exact .inl eq
  refine .inr (.inl ⟨?_,eq,?_⟩)
  · unfold NmiDeliveredAt
    rw [atK,step]
    exact h.trip.block
  · rw [eq,atK,back]
    exact ⟨h.trip.restore.resumes,h.flags,h.unchanged i⟩

end Kernel.Proofs.Direct.RunNmi.UserRoundTrip
