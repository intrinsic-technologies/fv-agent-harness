import Kernel.Proofs.NetRunPendingDenial
import Kernel.Proofs.ProcessRunExecChecked
import Kernel.Proofs.ProcessRunKillVisit
import Kernel.Proofs.ProcessRunExitWaiting

namespace Kernel.Proofs.Direct.SlotModel.NetRun.Denial
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Proofs.Direct.SlotModel.Schedule (modeAddr mode_nat)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

theorem rax_survivor (v : Fin 16) :
    Inside (FaultDispatch.SurvivorBytes v) (Direct.Schedule.procTF v + 112) 8 := by
  have hv := v.isLt
  unfold Inside
  rw [rax_nat]
  refine ⟨by omega,by omega,fun p lo hi => .inl (.inl (.inl ?_))⟩
  unfold Window
  rw [RoleLoader.proc_nat]
  omega

theorem mode_survivor (v : Fin 16) : Inside (FaultDispatch.SurvivorBytes v) (modeAddr v) 4 := by
  have hv := v.isLt
  unfold Inside
  rw [mode_nat]
  refine ⟨by omega,by omega,fun p lo hi => .inl (.inr (.inr ?_))⟩
  unfold Window
  rw [RoleLoader.proc_nat]
  omega

theorem Pending.survivor {v : Fin 16} {m n : Ram} (fr : Frame (FaultDispatch.SurvivorBytes v) m n)
    (h : Pending v m) : Pending v n :=
  ⟨(fr.load (n := 64) (rax_survivor v)).trans h.1,(fr.load (n := 32) (mode_survivor v)).trans h.2⟩

end Kernel.Proofs.Direct.SlotModel.NetRun.Denial
