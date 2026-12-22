import Kernel.Proofs.ScheduleRunParked
import Kernel.Proofs.ProcessRunReleasePlan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.FaultDispatch
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.PageTable Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.UserFault (Hardware)
open Kernel.Proofs.Direct.UserMap (cr3Addr count_nat)
open Kernel.Proofs.Direct.SlotModel.Schedule (Parked ParkedBytes)
open Kernel.Proofs.Direct.SlotModel.ProcessRun (AtCleanup releaseFixed releaseCost)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k l j : Nat}
  {base x y c d u u' : PlatformState} {i s t : Fin 16} {v : Int} {hv : Hardware v}
  {pid : BitVec 32} {result a ret : Addr} {m n : Ram} {T : Invariant} {o : StepObs}

theorem releasedParked (h : AtCleanup w e s i a ret c d) (ha : ExitStack a)
    (r : Parked t pid result c.cpu.external) : Parked t pid result d.cpu.external := by
  obtain ⟨z,hz,mt⟩ := h.release
  apply Parked.transfer (m := z.ram) _ mt.mem
  apply r.frame ((hz.frame ha).mono ?_)
  intro p hp
  have := hp.bounds
  have := ha.lo
  unfold releaseFixed FsRecovery.Close.OutsideTable Window
  refine ⟨?_,?_,?_,?_⟩ <;> omega

theorem Cleaned.parked (h : Cleaned w e s i a c d) (ha : ExitStack a)
    (r : Parked t pid result c.cpu.external) : Parked t pid result d.cpu.external := by
  apply r.frame ((h.table ha).mono ?_)
  intro p hp
  have := hp.bounds
  unfold Window
  rw [count_nat]
  omega

end Kernel.Proofs.Direct.SlotModel.FaultDispatch
