import Kernel.Proofs.NanoTimeResponse

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.NanoTime.Sys
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.PageTable
open Direct.ProcessRun (lm field RoleBytes role_eq RoleStep)
open Direct.Schedule (procTF_nat OutsideTF)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 360000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
variable {model c : PlatformState} {i j k l : Nat} {u : Fin 16}
variable {x z : View} {ip value : Addr} {J : Addr → UInt8 → Prop} {s : TraceStates}

namespace Response
variable (r : Response J w e sig model i j k l u ip x z)
include r

theorem layout (data : UserMap.LayoutWords x.ram) : UserMap.LayoutWords z.ram := by
  apply data.frame
  apply r.frame.mono
  intro p hp
  unfold UserMap.layoutArea Window at hp
  refine ⟨⟨.inr (.inr (.inl (by unfold inData; omega))),?_⟩,?_⟩
  · change ¬ Window 0x123fe80 152 p
    unfold Window
    omega
  · unfold SysTransition.OutsideCall OutsideTF Window
    rw [procTF_nat]
    omega

end Response

end Kernel.Proofs.Direct.SlotModel.NanoTime.Sys
