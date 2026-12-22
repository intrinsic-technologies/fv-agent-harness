import Kernel.Proofs.SysTransitionDelivery

namespace Kernel.Proofs.Direct.SlotModel.ProcessKill
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.ProcessRun
open Kernel.Proofs.Direct.SlotModel.SysTransition (IssuedCall OutsideCall)
open Direct.Schedule (procTF procTF_nat OutsideTF)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

theorem role_call (p : Fin 16) {q : Addr} (hq : RoleBytes q) :
    (OutsideCall p q ∧ ¬ Window 0x123fee0 56 q) ∧ Inputs q := by
  obtain ⟨k,win⟩ := hq
  have tf := procTF_nat p
  have pp := p.isLt
  have kk := k.isLt
  unfold Window at win
  refine ⟨⟨⟨?_,?_,?_⟩,?_⟩,SlotModel.Workspace.input (.inl ⟨by omega,by omega⟩)⟩
  all_goals (try unfold OutsideTF)
  all_goals (try unfold Window)
  all_goals omega

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {j l n : Nat}
  {b d : PlatformState} {i : Fin 16} {ip r : Addr} {t : Nat}

end Kernel.Proofs.Direct.SlotModel.ProcessKill
