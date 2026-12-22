import Kernel.Proofs.AssemblyRowPlan
import Kernel.Proofs.TrapLandingFields

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {k : Nat} {a c : PlatformState} {o : StepObs}

namespace SlotModel.SysTransition

theorem DispatchStep.dataFields (s : DispatchStep w e sig k a c o)
    (old : UserRun.DataFields a.cpu) : UserRun.DataFields c.cpu := by
  have keep {z : PlatformState} (dk : DataKept a z) : UserRun.DataFields z.cpu := by
    refine ⟨dk.ordinary old.data,?_⟩
    unfold UserInstr.BusLockOff
    rw [dk.debugctl]
    exact old.off
  rcases s with (s | ⟨_,_,_,_,eq⟩) | (irq | ⟨_,ret⟩)
  · exact keep s.step.data
  · have fields := ((old.raise (sig k)).kernelDebug e).complete e (raiseSignal (sig k) a)
    rw [eq] at fields
    exact fields
  · apply keep
    cases irq with
    | enter p => exact (dataEnter p.trip.enter p.prepared).2
    | leave p =>
      have t := (dataEnter p.trip.enter p.prepared).2
      exact ⟨p.data.ds.trans t.ds.symm,p.data.es.trans t.es.symm,p.data.fs.trans t.fs.symm,
        p.data.gs.trans t.gs.symm,p.data.debugctl.trans t.debugctl.symm⟩
  · exact keep ret.data

end SlotModel.SysTransition

namespace Assembly.Slice

theorem ExitStop.ordinary {b : PlatformState} {i : Fin 16} {l : Nat}
    (stop : ExitStop w e sig b k i l c) : UserAccess.OrdinaryData c.cpu := by
  obtain ⟨⟨_,_,_,_,_,exit⟩,_⟩ := stop
  exact (exit.history.fold (fun _ z => UserRun.DataFields z.cpu) exit.issued.call.fields
    (fun _ _ _ _ prev _ hit => hit.dispatch.dataFields prev)).data

end Assembly.Slice
end Kernel.Proofs.Direct
