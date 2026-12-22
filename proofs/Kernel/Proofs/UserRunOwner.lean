import Kernel.Proofs.UserFaultOwner
import Kernel.Proofs.RegistryRun
import Kernel.Proofs.SysTransitionDelivery
import Kernel.Proofs.UserRunAdvance

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.UserRun
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open SlotModel.FaultDispatch (Owner)
open SlotModel.SysTransition (IssuedCall)
open ProcessRun (Roles)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000
set_option pp.structureInstances false

variable {I : Invariant} {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {k h n : Nat} {b c d z : PlatformState} {i : Fin 16} {o r : StepObs} {ip : Addr}

theorem Transition.registry (step : Transition w e sig b k c i d o)
    (atK : RunSecurity.At I w e sig b k c) (user : c.cpu.CPL = 3)
    (owner : Owner i c) (roles : Roles (traceWith e sig b) k)
    (balanced : FsRun.Balanced c.cpu.external) :
    Owner i d ∧ Roles (traceWith e sig b) (k+1) ∧ FsRun.Balanced d.cpu.external := by
  obtain ⟨t,ret,eq⟩ := step.retirement
  obtain ⟨later,files⟩ := Registry.user_advance atK user ret.step ret.writes roles balanced
  rw [(step.edge.actual atK.state atK.covered).2.1] at files
  have state : d = (complete e (raiseSignal (sig k) c) t).1 := congrArg Prod.fst eq
  exact ⟨state.symm ▸ owner.retired atK ret,later,files⟩

theorem Transition.dispatchCall (step : Transition w e sig b k c i d o)
    (atK : RunSecurity.At I w e sig b k c) (issued : Issued w e sig b k c i n ip d)
    (roles : Roles (traceWith e sig b) k) (owner : Owner i c) :
    IssuedCall w e sig b k i n ip := by
  obtain ⟨cov,actual,_⟩ := step.edge.actual atK.state atK.covered
  refine ⟨atK.boot.2.1,cov,issued.observed atK step.edge roles owner.runnable owner.current,?_⟩
  rw [atK.state,actual]
  exact issued

theorem resumedRegistry (trip : RunNmi.UserRoundTrip i w e sig k c d z o r)
    (atK : RunSecurity.At I w e sig b k c) (src : AtUser w sig k i c)
    (owner : Owner i c) (roles : Roles (traceWith e sig b) k)
    (balanced : FsRun.Balanced c.cpu.external) :
    Owner i z ∧ Roles (traceWith e sig b) (k+2) ∧ FsRun.Balanced z.cpu.external := by
  refine ⟨owner.frame (trip.post.slot.root.trans owner.root.symm)
    (trip.frameInputs.mono fun _ hp => hp.input),?_⟩
  refine (Registry.nmi_advance atK trip.trip trip.retired.step roles balanced ?_).2
  intro kernel
  rw [src.ready.slot.user.cpl] at kernel
  contradiction

end Kernel.Proofs.Direct.UserRun
