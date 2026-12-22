import Kernel.Proofs.UserFaultPrefix
import Kernel.Proofs.UserFaultParked
import Kernel.Proofs.ProcessRunExitFrame
import Kernel.Proofs.UserRunAdvance

namespace Kernel.Proofs.Direct.SlotModel.FaultDispatch
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.PageTable Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.UserFault (Hardware)
open Kernel.Proofs.Direct.UserRun (AtTrap Transition)
open Kernel.Proofs.Direct.UserMap (cr3Addr)
open Kernel.Proofs.Direct.SlotModel.ProcessRun (releaseCost exitStatus)
open Kernel.Proofs.Direct.SlotModel.Schedule (Parked)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k l j : Nat}
  {base x y c d : PlatformState} {i t : Fin 16} {v : Int} {hv : Hardware v} {o : StepObs}
  {pid code : BitVec 32} {answer : Addr} {m n : Ram}

theorem scanParked (r : Parked t pid answer m) (ne : t ≠ i)
    (mem : Frame Direct.Inputs (ProcessRun.Orphan.result m i code) n) :
    Parked t pid answer n := by
  have live : ProcessRun.Orphan.state m t ≠ 3 := by
    unfold ProcessRun.Orphan.state
    rw [r.run]
    decide
  have same := ProcessRun.Orphan.result_peer code ne.symm live
  have keep := ProcessRun.Orphan.result_fixed m i code
  apply Parked.transfer _ mem
  apply r.frame
  rintro p (rax | id | mode)
  · apply keep
    unfold Window at rax
    unfold ProcessRun.Orphan.fixed Window
    exact ⟨fun _ => by omega,by omega⟩
  · exact same p id
  · apply keep
    unfold Window at mode
    unfold ProcessRun.Orphan.fixed Window
    exact ⟨fun _ => by omega,by omega⟩

end Kernel.Proofs.Direct.SlotModel.FaultDispatch
