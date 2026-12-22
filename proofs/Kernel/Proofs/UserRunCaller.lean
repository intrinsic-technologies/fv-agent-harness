import Kernel.Proofs.SysTransitionDelivery
import Kernel.Proofs.UserRunInterval

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.UserRun
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open SlotModel.Schedule (modeAddr mode_nat mode_inside)
open SlotModel.SysTransition (IssuedCall)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {k j h n : Nat} {b c d : PlatformState} {i : Fin 16} {ip : Addr}

theorem UserEdge.mode (path : Span e sig (UserEdge w e sig b i) k c j d)
    (src : AtUser w sig k i c) (slot : Fin 16) :
    memLoad d.cpu.external (modeAddr slot) 32 = memLoad c.cpu.external (modeAddr slot) 32 := by
  apply (UserEdge.protect path src).2.1.load
  have rd := mode_inside slot
  refine ⟨rd.1,rd.2.1,?_⟩
  intro p lo hi
  left
  change 0x200000 ≤ p.toNat ∧ p.toNat < 0x1200000
  rw [mode_nat] at lo hi
  omega

end Kernel.Proofs.Direct.UserRun
