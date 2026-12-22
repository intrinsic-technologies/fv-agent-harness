import Kernel.Proofs.IngressRunRequest
import Kernel.Proofs.IngressRunAttempt

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunIngress
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 320000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {rx : Rx}
  {x y b a z : PlatformState} {start k j l : Nat} {I : Invariant} {i : Fin 16} {t u : BusCpu}

theorem pauseAt (here : Reached I w e sig b l x)
    (entry : traceWith e sig b start = a) (path : RunNmi.UserPauses i w e sig start a j z)
    (lo : start ≤ l) (hi : l < j) :
    (∃ d c o r, RunNmi.UserRoundTrip i w e sig l x d c o r) ∨
      ∃ h c d o r, l = h+1 ∧ RunNmi.UserRoundTrip i w e sig h c x d o r := by
  have ticks := path.span
    (P := fun m s v f => (∃ d r, RunNmi.UserRoundTrip i w e sig m s v d f r) ∨
      ∃ h c o, m = h+1 ∧ RunNmi.UserRoundTrip i w e sig h c s v o f)
    (fun p => .inl ⟨_,_,p⟩) (fun p => .inr ⟨_,_,_,rfl,p⟩)
  have src := (ticks.traced entry (here.covered.mono lo)).2.2 l lo hi
  rw [here.actual] at src
  rcases src with ⟨_,_,p⟩ | ⟨h,_,_,eq,p⟩
  · exact .inl ⟨_,_,_,_,p⟩
  · exact .inr ⟨h,_,_,_,_,eq,p⟩

theorem Context.pauseCut (ctx : Context I FilterControl w e rx sig b l x y)
    (pre : PrivateBacked x.cpu.external)
    (entry : traceWith e sig b start = a) (path : RunNmi.UserPauses i w e sig start a j z)
    (lo : start ≤ l) (hi : l < j)
    (left : BusStep e (raiseSignal (sig l) x) t)
    (right : BusStep (withRx e rx) (raiseSignal (sig l) y) u) :
    Effects FilterControl w e rx sig b l x y t u := by
  rcases pauseAt ctx.left entry path lo hi with ⟨_,_,_,_,p⟩ | ⟨h,_,_,_,_,eq,p⟩
  · have user := p.trip.restore.resumes.1.symm.trans p.post.slot.user.cpl
    exact RunNmi.Prepared.entryEffects p.prepared ctx (ctx.pair.user user) pre left right
  · subst l
    exact ctx.userLeaveEffects pre p left right

end Kernel.Proofs.Direct.RunIngress
