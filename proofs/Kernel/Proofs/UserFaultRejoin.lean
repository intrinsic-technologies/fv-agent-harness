import Kernel.Proofs.UserFaultCleanupState
import Kernel.Proofs.TrapLandingFields
import Kernel.Proofs.UserFaultGuardPlan
import Kernel.Proofs.UserFaultGuardPop
import Kernel.Proofs.UserFaultReturn
import Kernel.Proofs.UserFaultCleanupEvent

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.FaultDispatch
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Proofs.Direct.UserFault (Hardware)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k l j : Nat}
  {a b c d : PlatformState} {o : StepObs} {v : Int} {hv : Hardware v} {i : Fin 16}

theorem CleanupStep.data (h : CleanupStep w e sig l b c o) : DataKept b c := by
  rcases h with ev | (step | sw)
  · cases ev with
    | trap p => exact TrapLanding.trap_data p
    | write p => exact (DataKept.raise b (sig l)).trans (.fixed p.fixed)
    | kernel p =>
      rcases p with pause | ⟨_,ret⟩
      · cases pause with
        | enter q => exact (dataEnter q.trip.enter q.prepared).2
        | leave q =>
          have before := (dataEnter q.trip.enter q.prepared).2
          have after := q.data
          exact ⟨after.ds.trans before.ds.symm,after.es.trans before.es.symm,
            after.fs.trans before.fs.symm,after.gs.trans before.gs.symm,
            after.debugctl.trans before.debugctl.symm⟩
      exact ret.data
  · exact TrapLanding.trap_data step
  · exact sw.data

theorem CleanupStep.dataBlock (path : Span e sig (CleanupStep w e sig) l b j c) :
    DataKept b c :=
  path.fold (fun _ z => DataKept b z) (.refl _) fun _ _ _ _ prev _ step => prev.trans step.data

theorem ExitMachine.context (out : ExitMachine w e c) (ctx : Context w e b)
    (caches : Trap.Caches b c) (data : DataKept b c) : Context w e c := by
  have ss := caches.stack ctx.ss
  exact ⟨out.ready,out.memory.trap,caches.cs ctx.cs,ss.symm ▸ ctx.ss,
    caches.nonCode ctx.ss ctx.nonCode,caches.flatStack ctx.ss ctx.flatStack,
    data.segments ctx.data,out.system,out.image,out.memory.holes,out.off⟩

end Kernel.Proofs.Direct.SlotModel.FaultDispatch
