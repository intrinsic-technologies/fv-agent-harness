import Kernel.Proofs.NetRunProtection
import Kernel.Proofs.UserRunInterval
import Kernel.Proofs.RunNmiAtUser
import Kernel.Proofs.RunNmiDispatchAfter

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NetRun
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Kernel.Spec.Execution Kernel.Spec.PageTable
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {I : Invariant}
  {b a d c : PlatformState} {k l : Nat} {o r : StepObs} {s : Fin 16}

theorem Uncharged.userSpan (h : Uncharged e sig b k a) (hb : Booted pin w e b)
    (path : Span e sig (UserRun.UserEdge w e sig b s) k a l c) : Uncharged e sig b l c :=
  h.advance hb (path.map fun _ _ _ _ _ step => silent step.quiet.2.2)
    (path.fold (fun _ z => Frame BudgetBytes a.cpu.external z.cpu.external) (Frame.refl _)
      fun _ _ _ _ old _ step => old.trans (step.frame.mono fun _ hp => BudgetBytes.stable hp s))

theorem Uncharged.nmiEnter (h : Uncharged e sig b k a) (hb : Booted pin w e b)
    (trip : RunNmi.UserRoundTrip s w e sig k a d c o r) :
    Uncharged e sig b (k+1) d :=
  ⟨(h.before.edge hb trip.trip.enter (silent trip.trip.delivery.quiet.2.2)).2,
    h.budget.trans (trip.arrival.stable.mono fun _ hp => (BudgetBytes.nic hp hb.1).1)⟩

theorem Uncharged.nmi_tick (h : Uncharged e sig b (k+1) d) (hb : Booted pin w e b)
    (trip : RunNmi.UserRoundTrip s w e sig k a d c o r) :
    Obligation w e sig b (k+1) ∧ Uncharged e sig b (k+2) c := by
  have leave := SlotModel.leavingFrame trip.arrival.stable trip.trip
  have budget := leave.mono (Q := BudgetBytes) fun _ hp => (BudgetBytes.nic hp hb.1).1
  have quiet := trip.trip.restore.quiet.2.2
  refine ⟨h.quiet_tick hb trip.landing.1 ?_ trip.trip.leave quiet budget ?_,
    (h.before.edge hb trip.trip.leave (silent quiet)).2,h.budget.trans budget⟩
  · rw [trip.trip.delivery.rip]
    decide
  · apply guarded_store hb h.before.state trip.trip.leave trip.uniformLeave
      (leave.mono fun _ hp => hp.1)
    intro q v mem
    rw [trip.trip.restore.stores] at mem
    contradiction

end Kernel.Proofs.Direct.NetRun
