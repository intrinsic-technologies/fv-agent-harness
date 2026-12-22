import Kernel.Proofs.RunNmiLaunch
import Kernel.Proofs.RunNmiPrefix
import Kernel.Proofs.RunServiceAssembly
import Kernel.Proofs.FsRunAssembly
import Kernel.Proofs.FlowCertAssemblyUserPauses

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunNmi
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Proofs.Direct.Assembly (Here User Device Move Advance Stop)
open RunService (Registration)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 340000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b x y z : PlatformState} {k j : Nat} {i : Fin 16} {o r : StepObs} {S : Invariant}

namespace UserRoundTrip

variable (p : UserRoundTrip i w e sig k x y z o r)
include p

theorem deviceCuts (hb : Booted pin w e b) (cov : CoveredPrefix e sig b k)
    (d : Device w e sig b k x) (reg : Registration e sig b k x) :
    Device w e sig b (k+1) y ∧ Device w e sig b (k+2) z := by
  refine ⟨?_,(d.roundTrip hb cov p reg).1⟩
  have eq := (PlatformStepResult.next.inj (p.retired.step.retire.symm.trans p.trip.enter)).1
  rw [← eq]
  exact (d.retire hb p.retired reg).1

theorem resumeRegistered (cur : Here w e sig b (k+1) y) (u : User w e sig b k x i)
    (atX : traceWith e sig b k = x) (reg : Registration e sig b k x) :
    User w e sig b (k+2) z i ∧ Registration e sig b (k+2) z ∧
      Device w e sig b (k+1) y ∧ Registration e sig b (k+1) y := by
  have cov := cur.covered.mono (Nat.le_succ k)
  obtain ⟨first,second⟩ := p.deviceCuts cur.boot cov u.system.device reg
  obtain ⟨arrival,after⟩ := reg.roundTrip cur.boot p
  exact ⟨FsRun.nmi_return u atX cov p second,after,first,arrival⟩

end UserRoundTrip

abbrev registeredTick (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (i : Fin 16) : Check := fun l a c s =>
  UserRun.UserEdge w e sig b i l a c s ∧ Here w e sig b l a ∧ Stop w e sig b l a ∧
    Device w e sig b l a ∧ Registration e sig b l a ∧ Advance w e sig b l a

theorem UserPauses.registeredSpan (path : UserPauses i w e sig k x j z)
    (cur : Here w e sig b k x) (u : User w e sig b k x i) (reg : Registration e sig b k x) :
    User w e sig b j z i ∧ Here w e sig b j z ∧ Registration e sig b j z ∧
      Span e sig (registeredTick w e sig b i) k x j z := by
  induction path with
  | nil => exact ⟨u,cur,reg,.zero _ _⟩
  | cons p _ ih =>
    obtain ⟨enter,stop,mid⟩ := u.firstNmi cur p
    obtain ⟨post,after,device,arrival⟩ := p.resumeRegistered mid u cur.atIndex reg
    obtain ⟨last,here,registered,tail⟩ := ih (p.resumedHere mid post) post after
    have first := UserRun.UserEdge.enter p cur u.cpu u.system.device.boundary
    have both := p.trip.detour (P := registeredTick w e sig b i)
      ⟨first,cur,.user u,u.system.device,reg,enter⟩
      ⟨.leave p,mid,stop,device,arrival,p.advanceTo post⟩
    exact ⟨last,here,registered,both.span.trans tail⟩

end Kernel.Proofs.Direct.RunNmi
