import Kernel.Proofs.UserRunHistory
import Kernel.Proofs.SlotModelUser
import Kernel.Proofs.RunServiceCall
import Kernel.Proofs.RunServiceRingRule
import Kernel.Proofs.TrapLandingHistory
import Kernel.Proofs.RunServiceMarked

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.UserRun
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.PageTable
open SlotModel.TrapLanding (UserStep Dispatched cost)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000
set_option pp.structureInstances false

structure MarkedUser (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (h k : Nat) (i : Fin 16) (c : PlatformState) : Prop where
  user : AtUser w sig k i c
  tables : TableFrame b c
  device : RunService.Marked e sig b h k c

def MarkedFault (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (h k : Nat) (i : Fin 16) (d : PlatformState) : Prop :=
  AtTrap w sig k i d ∧ ∃ v, UserFault.Hardware v ∧
    Resume.PlanCost e sig (UserStep w e sig) (cost v) k d (fun j y =>
      Dispatched w e i v d y ∧ RunService.Marked e sig b h j y ∧
        TableFrame b y ∧ DataFields y.cpu ∧ Prior sig j y)

def MarkedNext (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (h k : Nat) (c : PlatformState) (i : Fin 16)
    (d : PlatformState) (o : StepObs) : Prop :=
  RunService.Marked e sig b h (k+1) d ∧ TableFrame b d ∧
    (MarkedUser w e sig b h (k+1) i d ∨ MarkedFault w e sig b h (k+1) i d ∨
     (∃ n ip, RunService.AtCall w e sig b h k c i n ip d) ∨
     ∃ z r, RunNmi.UserRoundTrip i w e sig k c d z o r ∧ MarkedUser w e sig b h (k+2) i z)

variable {I : Invariant} {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {h k : Nat} {b c d : PlatformState} {i : Fin 16} {o : StepObs}

theorem Transition.fault (step : Transition w e sig b k c i d o)
    (atK : RunSecurity.At I w e sig b k c) (old : MarkedUser w e sig b h k i c)
    (trap : AtTrap w sig (k+1) i d) : MarkedFault w e sig b h (k+1) i d := by
  have frame := old.tables.trans (step.tables atK)
  obtain ⟨t,ret,eq⟩ := step.retirement
  have state : d = (complete e (raiseSignal (sig k) c) t).1 := congrArg Prod.fst eq
  subst d
  obtain ⟨v,hv,plan⟩ := old.device.fault atK old.user ret trap
  refine ⟨trap,v,hv,?_⟩
  apply plan.history.weaken
  rintro j y ⟨path,_,arrived,dev⟩
  have keep := path.fold (fun l z => TableFrame b z ∧ Prior sig l z) ⟨frame,trap.prior⟩
    (fun _ _ _ _ pre _ hit => ⟨pre.1.trans hit.descriptors,hit.prior⟩)
  exact ⟨arrived,dev,keep.1,⟨arrived.data.ordinary trap.data,arrived.busOff trap.off⟩,keep.2⟩

theorem Transition.marked (step : Transition w e sig b k c i d o)
    (atK : RunSecurity.At I w e sig b k c) (old : MarkedUser w e sig b h k i c) :
    MarkedNext w e sig b h k c i d o := by
  obtain ⟨t,ret,eq⟩ := step.retirement
  have state : d = (complete e (raiseSignal (sig k) c) t).1 := congrArg Prod.fst eq
  have dev : RunService.Marked e sig b h (k+1) d := state.symm ▸ old.device.retire atK.boot ret
  have tables := old.tables.trans (step.tables atK)
  refine ⟨dev,tables,?_⟩
  rcases step.route with (user | trap | ⟨n,ip,call⟩) | ⟨z,r,trip⟩
  · exact .inl ⟨user,tables,dev⟩
  · exact .inr (.inl (step.fault atK old trap))
  · exact .inr (.inr (.inl ⟨n,ip,call,dev,(step.edge.actual atK.state atK.covered).1⟩))
  · exact .inr (.inr (.inr ⟨z,r,trip,trip.atUser old.user,tables.trans (.userLeave trip),
      old.device.roundTrip atK.boot atK.covered trip⟩))

end Kernel.Proofs.Direct.UserRun
