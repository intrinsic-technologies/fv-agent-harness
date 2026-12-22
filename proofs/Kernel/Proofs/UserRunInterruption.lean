import Kernel.Proofs.UserRunVisit

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.UserRun
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open SlotModel.FaultDispatch (Owner)
open ProcessRun (Roles)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {k j n : Nat} {b c d x z : PlatformState} {i : Fin 16} {o r : StepObs}

private theorem lastPair (past : RunNmi.UserPauses i w e sig k c j d)
    (trip : RunNmi.UserRoundTrip i w e sig j d x z o r) :
    RunNmi.UserPauses i w e sig k c (j+2) z := by
  induction past with
  | nil => exact .cons trip (.nil _ _)
  | cons head _ rest => exact .cons head (rest trip)

theorem AtUser.interrupted (src : AtUser w sig k i c) (hb : Booted pin w e b)
    (path : Span e sig (RunEdge w e sig) 0 b k c) (up : Bool)
    (dev : if up then RunService.Managed e sig b 0 k c else RunService.Unused e sig b k c)
    (owner : Owner i c) (roles : Roles (traceWith e sig b) k)
    (balanced : FsRun.Balanced c.cpu.external) (pauses : RunNmi.UserPauses i w e sig k c j d)
    (trip : RunNmi.UserRoundTrip i w e sig j d x z o r) (limit : n = j ∨ n = j+1) :
    Span e sig (UserEdge w e sig b i) k c (n+1) (traceWith e sig b (n+1)) ∧
      ∃ l, n < l ∧ l ≤ n+2 ∧ RunNmi.UserPauses i w e sig k c l (traceWith e sig b l) := by
  obtain ⟨history,old,device,_⟩ := src.launchPauses hb path up dev owner roles balanced pauses
  have now := old.sinceBoot hb (path.trans (history.map fun _ _ _ _ _ tick => tick.run))
  have enter := UserEdge.enter trip now old (launchBoundary up device)
  have handler := history.snoc trip.trip.enter enter
  have both := handler.snoc trip.trip.leave (UserEdge.leave trip)
  obtain ⟨_,_,atX,atZ,_⟩ := trip.trip.actual now.atIndex now.covered
  refine ⟨?_,j+2,by omega,by omega,?_⟩
  · rcases limit with last | last
    · rw [last,atX]
      exact handler
    · rw [last]
      change Span e sig (UserEdge w e sig b i) k c (j+2) (traceWith e sig b (j+2))
      rw [atZ]
      exact both
  · rw [atZ]
    exact lastPair pauses trip

end Kernel.Proofs.Direct.UserRun
