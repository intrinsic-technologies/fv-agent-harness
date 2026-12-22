import Kernel.Proofs.FamilyVmWords
import Kernel.Proofs.FlowCertAssemblyResources
import Kernel.Proofs.RunGuardRecurringSurvivorFrame
import Kernel.Proofs.RunServiceExit

namespace Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.Schedule (procTF procTF_nat)
open Kernel.Proofs.Direct.SlotModel.SysTransition (OutsideCall rax_nat)
open Kernel.Proofs.Direct.Assembly.Slice (ResourceBytes)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {s : Fin 16} {p : Addr}

theorem keptAt (inp : Inputs p) (lo : p.toNat < 0x123fe18)
    (tf : ¬ Window (0x20d410 + 912*s.val) 176 p)
    (cnt : ¬ Window (0x20d210 + 912*s.val + 0x2f0) 16 p) (usr : ¬ Window 0x62a980 8 p) :
    OutsideCall s p ∧ Unmap.safe s p ∧ offResult s p ∧ Inputs p := by
  have tfn := procTF_nat s
  have ra := rax_nat s
  unfold Window at tf cnt usr
  refine ⟨⟨?_,?_,?_⟩,⟨?_,outside_kept s (Direct.UserAlloc.kept.low s lo ?_)⟩,?_,inp⟩
  · unfold Schedule.OutsideTF Window
    rw [tfn]
    omega
  · unfold Window; omega
  · unfold Window; omega
  · unfold Window; omega
  · unfold Window; omega
  · unfold offResult Window
    rw [ra]
    omega

theorem resourceKept (hp : ResourceBytes p) :
    OutsideCall s p ∧ Unmap.safe s p ∧ offResult s p ∧ Inputs p := by
  refine ⟨hp.call s,?_,?_,hp.records.input⟩
  ·
    have cnt := Direct.UserMap.count_nat s
    have tbl := (BootPT.slot_bounds s).1
    have base := (SlotMap.table_geometry s (p := 3) (by decide)).1
    unfold Unmap.safe outside Direct.UserMap.leaves Window
    unfold ResourceBytes Direct.UserAlloc.brkArea Window at hp
    rcases hp with g | ⟨v,h⟩ <;> omega
  · unfold offResult Window
    rw [rax_nat]
    unfold ResourceBytes Direct.UserAlloc.brkArea Window at hp
    rcases hp with g | ⟨v,h⟩ <;> omega

theorem driverKept (hp : RunService.DriverWord p) :
    OutsideCall s p ∧ Unmap.safe s p ∧ offResult s p ∧ Inputs p := by
  have rg := hp.range
  have sl := s.isLt
  exact keptAt hp.input (by omega) (by unfold Window; omega) (by unfold Window; omega)
    (by unfold Window; omega)

theorem tableKept (hp : FsRun.TableBytes p) :
    OutsideCall s p ∧ Unmap.safe s p ∧ offResult s p ∧ Inputs p := by
  have inp : Inputs p := hp.records.input
  have sl := s.isLt
  rcases hp with (h | h) | ⟨v,h⟩ | ⟨q,h⟩ | ⟨q,h⟩
  · unfold Window at h
    exact keptAt inp (by omega) (by unfold Window; omega) (by unfold Window; omega)
      (by unfold Window; omega)
  · exact keptAt inp (by omega) (by unfold Window; omega) (by unfold Window; omega)
      (by unfold Window; omega)
  · have vl := v.isLt
    unfold Window at h
    exact keptAt inp (by omega) (by unfold Window; omega) (by unfold Window; omega)
      (by unfold Window; omega)
  · have ql := q.isLt
    unfold Window at h
    exact keptAt inp (by omega) (by unfold Window; omega) (by unfold Window; omega)
      (by unfold Window; omega)
  · have ql := q.isLt
    unfold Window at h
    exact keptAt inp (by omega) (by unfold Window; omega) (by unfold Window; omega)
      (by unfold Window; omega)

theorem contextKept {v : Fin 16} (ne : v ≠ s) (hp : RoleLoader.ContextRegion v p) :
    OutsideCall s p ∧ Unmap.safe s p ∧ offResult s p ∧ Inputs p := by
  have inp : Inputs p := (RunGuardCold.survivorRegion ne hp).1.1.input
  have sl := s.isLt
  have vl := v.isLt
  have pv := RoleLoader.proc_nat v
  have nv : v.val ≠ s.val := fun h => ne (Fin.ext h)
  unfold RoleLoader.ContextRegion RoleLoader.SavedRegion Window at hp
  rw [pv] at hp
  exact keptAt inp (by omega) (by unfold Window; omega) (by unfold Window; omega)
    (by unfold Window; omega)

def OwnWords (s : Fin 16) (p : Addr) : Prop :=
  Window 0x20d1f8 4 p ∨ Window (0x20d210 + 912*s.val + 0x2cc) 4 p ∨
    Window (0x20d210 + 912*s.val + 0x2d8) 16 p ∨ Window (0x20d210 + 912*s.val) 512 p

theorem ownKept (hp : OwnWords s p) :
    OutsideCall s p ∧ Unmap.safe s p ∧ offResult s p ∧ Inputs p := by
  have sl := s.isLt
  have inp : Inputs p := by
    apply FsRun.Records.input
    unfold FsRun.Records
    unfold OwnWords Window at hp
    omega
  unfold OwnWords Window at hp
  exact keptAt inp (by omega) (by unfold Window; omega) (by unfold Window; omega)
    (by unfold Window; omega)

end Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm
