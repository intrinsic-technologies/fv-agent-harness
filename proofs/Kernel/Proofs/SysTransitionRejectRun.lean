import Kernel.Proofs.RunServiceAcq
import Kernel.Proofs.SysTransitionStart

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Proofs.Direct.ProcessRun
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000
set_option pp.structureInstances false

variable {I : Invariant} {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {k j n m t : Nat} {b c d : PlatformState} {i : Fin 16} {ip r : Addr}

theorem userIssue (p : Resume.Boundary (RunPrefix I) w e sig b j c)
    (src : UserRun.AtUser w sig j i c)
    (ret : UserRun.Retired w e sig j c i
      (UserRun.callResult (input e (raiseSignal (sig j) c)) n ip)) :
    Resume.PlanCost e sig (RunEdge w e sig) 1 j c
      (fun l z => l = j+1 ∧ z = traceWith e sig b (j+1)) := by
  let a := raiseSignal (sig j) c
  have ev : (UserRun.callResult (input e a) n ip).Current_Event = a.cpu.Current_Event := by
    unfold UserRun.callResult UserRun.normalExit
    split <;> rfl
  have edge := ret.ordinary_edge p src.ready.slot (UserRun.call_controls (input e a) n ip).nmi
  have eq := (Edge.actual ret.step.retire p.atIndex p.covered).2.1
  refine Live.single (I := fun k x => k = j ∧ x = c) (G := fun _ _ => False)
    ⟨rfl,rfl⟩ ?_ (fun _ _ _ h => h.elim)
  rintro _ _ _ _ ⟨rfl,rfl⟩ _
  exact ⟨_,_,ret.step.retire,edge,⟨rfl,eq.symm⟩,fun h => ev.symm.trans h⟩

end Kernel.Proofs.Direct.SlotModel.SysTransition
