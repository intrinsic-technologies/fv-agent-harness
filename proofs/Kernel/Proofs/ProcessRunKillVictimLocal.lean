import Kernel.Proofs.SysTransitionPark

namespace Kernel.Proofs.Direct.SlotModel.ProcessKill
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.ProcessRun
open Kernel.Proofs.Direct.SlotModel.SysTransition (OutsideCall SavedFrame)
open Direct.Schedule (procTF_nat OutsideTF)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000
set_option pp.structureInstances false

theorem saved_call {i : Fin 16} (ne : (0 : Fin 16) ≠ i) {p : Addr} (hp : SavedFrame 0 p) :
    OutsideCall i p ∧ Inputs p := by
  refine ⟨?_,SavedFrame.input hp⟩
  have diff : (0 : Nat) ≠ i.val := fun eq => ne (Fin.ext eq)
  have t0 := procTF_nat 0
  have ti := procTF_nat i
  have ii := i.isLt
  unfold SavedFrame Window at hp
  unfold OutsideCall OutsideTF Window
  simp only [Fin.val_zero] at t0
  omega

end Kernel.Proofs.Direct.SlotModel.ProcessKill
