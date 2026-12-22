import Kernel.Proofs.LoaderBoundaryAvoid
import Kernel.Proofs.SysTransitionAnswer

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees
open Kernel.Proofs.Direct.ProcessRun
open Direct.LoaderBoundary (AvoidCert)
open Kernel.Proofs.Direct.SlotModel.SysTransition (Origin Fresh number popped popped_keep popped_sp
  popped_bp Rejected Answer OutsideCall)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {j : Nat} {s : TraceStates} {i : Fin 16} {ip dst : Addr} {x y z v : View}

theorem call_outside_field (i : Fin 16) {off : Nat} (lo : 688 ≤ off) (hi : off + 4 ≤ 912) :
    Inside (OutsideCall i) (fieldAddr i off) 4 := by
  have e := field_nat i (off := off) (by omega)
  have t := Direct.Schedule.procTF_nat i
  have := i.isLt
  refine ⟨by omega,by omega,fun p l u => ?_⟩
  unfold OutsideCall Direct.Schedule.OutsideTF Window
  rw [t]
  omega

end Kernel.Proofs.Direct.SlotModel.ProcessRun
