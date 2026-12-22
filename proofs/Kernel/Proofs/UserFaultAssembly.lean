import Kernel.Proofs.Assembly
import Kernel.Proofs.UserFaultGuardPlan
import Kernel.Proofs.UserFaultGuardPop
import Kernel.Proofs.UserFaultReturn

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.FaultDispatch
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.UserRun (AtTrap Transition Prior UserMemory)
open Kernel.Proofs.Direct.UserFault (Hardware index)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000
set_option pp.structureInstances false

variable {I : Invariant} {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {k j l : Nat} {base a b c x y : PlatformState} {i : Fin 16} {o : StepObs}
  {v : Int} {hv : Hardware v}

theorem trapFrame (p : RunSecurity.At I w e sig base (k+1) y)
    (step : Transition w e sig base k x i y o) :
    Frame (UserRun.Stable i) x.cpu.external y.cpu.external := by
  obtain ⟨t,ret,eq⟩ := step.retirement
  have cfg := step.edge.timing.2.2.1.symm.trans p.cfg
  have state : y = (complete e (raiseSignal (sig k) x) t).1 := congrArg Prod.fst eq
  rw [state]
  exact UserRun.stable p.boot.1 ret.writes ret.step
    ((congrArg (·.dma) cfg).trans (entry p.boot).dma)
    ((congrArg (·.mmioBase) cfg).trans (entry p.boot).bar)

theorem trapOwner (p : RunSecurity.At I w e sig base (k+1) y)
    (user : Assembly.User w e sig base k x i)
    (step : Transition w e sig base k x i y o) (land : AtTrap w sig (k+1) i y) :
    Owner i y := by
  have old : Owner i x := ⟨user.cpu.ready.slot.root,user.current,user.runnable⟩
  exact old.frame (land.trap.root.trans old.root.symm)
    ((trapFrame p step).mono fun _ hp => guards_stable hp)

theorem stubTick (h : TrapLanding.UserStep w e sig k x y o) (pc : RunControl x) :
    Assembly.Tick w e sig base k x y o :=
  ⟨h.priv.1,pc,h.run,h.modelReplay,.inl h.live.uart⟩

theorem dispatchTick (h : Trap.Checked w e sig k x y o) (pc : RunControl x) :
    Assembly.Tick w e sig base k x y o :=
  ⟨h.priv.1,pc,h.run,h.modelReplay,.inl h.live.uart⟩

theorem dispatchTicks (he : EnvValid c6iMetalLayout e) (land : AtTrap w sig (k+1) i y)
    (owner : Owner i y) (hv : Hardware v) (arr : TrapLanding.Dispatched w e i v y a) :
    Resume.PlanCost e sig (Assembly.Tick w e sig base) (steps (index v hv)) j a
      (fun l c => Span e sig (Trap.ProtectedStep w e sig) j a l c ∧
        ExitReached w e i (index v hv) a c ∧ RunControl c) := by
  have ctx := arrival_context land.toLanding land.off arr
  have own := arrival_owner owner arr
  have plan := ctx.controlledCall (k := j) (sig := sig) he own (arrival_call own hv arr)
  apply (plan.history.map (Q := Assembly.Tick w e sig base)
    fun _ _ _ _ _ edge => dispatchTick edge.1.1 edge.2).weaken
  rintro l c ⟨path,_,exit⟩
  exact ⟨path.map (fun _ _ _ _ _ edge => edge.1),exit,exit.control⟩

end Kernel.Proofs.Direct.SlotModel.FaultDispatch
