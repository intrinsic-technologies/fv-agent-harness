import Kernel.Proofs.RunServiceManaged
import Kernel.Proofs.TrapLandingPriority

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunService
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open SlotModel.TrapLanding.Debug (Physical Reentry)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {e : PlatformEnv} {sig : SignalSchedule} {w : InitialWorld}
  {b x y : PlatformState} {k j h : Nat} {o : StepObs} {i : Fin 16}

theorem Managed.debugStep (a : Managed e sig b h k x)
    (hb : Booted pin w e b) (cov : CoveredPrefix e sig b k)
    (edge : Edge e sig k x y o) (s : Physical w e sig k x y o) :
    Managed e sig b h (k+1) y := by
  rcases s with normal | ⟨_,_,entry,_,eq⟩
  · have path : Span e sig (SlotModel.TrapLanding.Debug.Step w e sig) k x (k+1) y :=
      .snoc (.zero _ _) edge normal.step
    refine ⟨a.toMarked.through hb cov path (fun tick =>
      ⟨tick.priv.1,tick.live.quiet.2.2,.debug tick,.debug tick⟩) (normal.inputs.mono fun _ => counter_input) ?_,
      a.registered.edge edge (.debug normal.step)⟩
    intro down
    exact (MacLog.flag_frame fun n => normal.inputs _ (DriverWord.input (.inr ⟨n,rfl⟩))).trans down
  · let u := raiseSignal (sig k) x
    have state : (complete e u (UserFault.debugResult e u)).1 = y := congrArg Prod.fst eq
    rw [← state]
    exact a.retire hb entry.retirement

theorem Managed.physical (a : Managed e sig b h k x)
    (hb : Booted pin w e b) (cov : CoveredPrefix e sig b k)
    (path : Span e sig (Physical w e sig) k x j y) : Managed e sig b h j y :=
  (path.fold (fun l z => Managed e sig b h l z ∧ CoveredPrefix e sig b l)
    ⟨a,cov⟩ fun _ _ _ _ pre edge s =>
      ⟨pre.1.debugStep hb pre.2 edge s,(edge.actual pre.1.actual pre.2).1⟩).1

end Kernel.Proofs.Direct.RunService
