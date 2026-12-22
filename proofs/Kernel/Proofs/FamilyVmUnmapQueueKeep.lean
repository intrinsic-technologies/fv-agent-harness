import Kernel.Proofs.FamilyVmReady
import Kernel.Proofs.FamilyVmBrkReady
import Kernel.Proofs.ProcessRunTail
import Kernel.Proofs.SysTransitionPark
import Kernel.Proofs.EgressRunPassive

namespace Kernel.Proofs.Direct.NetRun.DenialVisit.Memory
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm (keptAt lowB BrkKeep)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {s : Fin 16} {p : Addr}

theorem txKeepU (hp : EgressRun.TxIndices p) :
    SlotModel.SysTransition.OutsideCall s p ∧ SlotModel.UserAlloc.Unmap.safe s p ∧
      SlotModel.UserAlloc.offResult s p ∧ Direct.Inputs p := by
  have sl := s.isLt
  have hp : Window 0x62a9e4 4 p := hp
  unfold Window at hp
  exact keptAt (SlotModel.Workspace.input (.inl ⟨by omega,by omega⟩)) (by omega)
    (by unfold Window; omega) (by unfold Window; omega) (by unfold Window; omega)

theorem txKeepB (hp : EgressRun.TxIndices p) : BrkKeep s p := by
  have sl := s.isLt
  have hp : Window 0x62a9e4 4 p := hp
  unfold Window at hp
  exact lowB (SlotModel.Workspace.input (.inl ⟨by omega,by omega⟩)) (by omega)
    (by unfold Window; omega) (by unfold Window; omega) (by unfold Window; omega)

theorem counterKeepU (hp : RunService.CounterBytes p) :
    SlotModel.SysTransition.OutsideCall s p ∧ SlotModel.UserAlloc.Unmap.safe s p ∧
      SlotModel.UserAlloc.offResult s p ∧ Direct.Inputs p := by
  have sl := s.isLt
  have hp : Window 0x62a9e8 4 p := hp
  unfold Window at hp
  exact keptAt (SlotModel.Workspace.input (.inl ⟨by omega,by omega⟩)) (by omega)
    (by unfold Window; omega) (by unfold Window; omega) (by unfold Window; omega)

theorem counterKeepB (hp : RunService.CounterBytes p) : BrkKeep s p := by
  have sl := s.isLt
  have hp : Window 0x62a9e8 4 p := hp
  unfold Window at hp
  exact lowB (SlotModel.Workspace.input (.inl ⟨by omega,by omega⟩)) (by omega)
    (by unfold Window; omega) (by unfold Window; omega) (by unfold Window; omega)

theorem filterKeepU (hp : Window 0x62a9c0 22 p) :
    SlotModel.SysTransition.OutsideCall s p ∧ SlotModel.UserAlloc.Unmap.safe s p ∧
      SlotModel.UserAlloc.offResult s p ∧ Direct.Inputs p := by
  have sl := s.isLt
  unfold Window at hp
  exact keptAt (SlotModel.Workspace.input (.inl ⟨by omega,by omega⟩)) (by omega)
    (by unfold Window; omega) (by unfold Window; omega) (by unfold Window; omega)

theorem filterKeepB (hp : Window 0x62a9c0 22 p) : BrkKeep s p := by
  have sl := s.isLt
  unfold Window at hp
  exact lowB (SlotModel.Workspace.input (.inl ⟨by omega,by omega⟩)) (by omega)
    (by unfold Window; omega) (by unfold Window; omega) (by unfold Window; omega)

theorem fdKeepU {v : Fin 16} (hp : SlotModel.ProcessRun.fdBytes v p) :
    SlotModel.SysTransition.OutsideCall s p ∧ SlotModel.UserAlloc.Unmap.safe s p ∧
      SlotModel.UserAlloc.offResult s p ∧ Direct.Inputs p := by
  have sl := s.isLt
  have vl := v.isLt
  unfold SlotModel.ProcessRun.fdBytes Window at hp
  exact keptAt (SlotModel.Workspace.input (.inl ⟨by omega,by omega⟩)) (by omega)
    (by unfold Window; omega) (by unfold Window; omega) (by unfold Window; omega)

theorem fdKeepB {v : Fin 16} (hp : SlotModel.ProcessRun.fdBytes v p) : BrkKeep s p := by
  have sl := s.isLt
  have vl := v.isLt
  unfold SlotModel.ProcessRun.fdBytes Window at hp
  exact lowB (SlotModel.Workspace.input (.inl ⟨by omega,by omega⟩)) (by omega)
    (by unfold Window; omega) (by unfold Window; omega) (by unfold Window; omega)

theorem savedKeepU (ne : s ≠ 0) (hp : SlotModel.SysTransition.SavedFrame 0 p) :
    SlotModel.SysTransition.OutsideCall s p ∧ SlotModel.UserAlloc.Unmap.safe s p ∧
      SlotModel.UserAlloc.offResult s p ∧ Direct.Inputs p := by
  have sl := s.isLt
  have nz : s.val ≠ 0 := fun h => ne (Fin.ext h)
  unfold SlotModel.SysTransition.SavedFrame Window at hp
  rw [Schedule.procTF_nat] at hp
  simp only [Fin.val_zero] at hp
  exact keptAt (SlotModel.Workspace.input (.inl ⟨by omega,by omega⟩)) (by omega)
    (by unfold Window; omega) (by unfold Window; omega) (by unfold Window; omega)

theorem savedKeepB (ne : s ≠ 0) (hp : SlotModel.SysTransition.SavedFrame 0 p) : BrkKeep s p := by
  have sl := s.isLt
  have nz : s.val ≠ 0 := fun h => ne (Fin.ext h)
  unfold SlotModel.SysTransition.SavedFrame Window at hp
  rw [Schedule.procTF_nat] at hp
  simp only [Fin.val_zero] at hp
  exact lowB (SlotModel.Workspace.input (.inl ⟨by omega,by omega⟩)) (by omega)
    (by unfold Window; omega) (by unfold Window; omega) (by unfold Window; omega)

end Kernel.Proofs.Direct.NetRun.DenialVisit.Memory
