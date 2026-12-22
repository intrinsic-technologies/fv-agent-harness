import Kernel.Proofs.ProcessRunKillVictimTicks

namespace Kernel.Proofs.Direct.SlotModel.ProcessKill
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.ProcessRun
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 320000

theorem localKillCases (s : TraceStates) (k : Nat) (i : Fin 16) :
    ((∃ v cost, Rejected s k v cost) ∨ ScanCall s k i) ∨ ∃ t, VictimCallAt s k i t := by
  by_cases nine : (s k).cpu.GPR[6] = 9
  · by_cases bad : BadPid (s k).cpu.GPR[7]
    · exact .inl (.inl ⟨esrch, 224, .inr (.inl ⟨nine, bad, rfl, rfl⟩)⟩)
    by_cases hit : ∃ t, VictimCallAt s k i t
    · exact .inr hit
    exact .inl (.inr ⟨.inl nine, bad, fun t v => hit ⟨t, nine, bad, v⟩⟩)
  by_cases zero : (s k).cpu.GPR[6] = 0
  · by_cases bad : BadPid (s k).cpu.GPR[7]
    · exact .inl (.inl ⟨esrch, 227, .inr (.inr ⟨zero, bad, rfl, rfl⟩)⟩)
    exact .inl (.inr ⟨.inr zero, bad, fun _ v => v.2.2.1 zero⟩)
  exact .inl (.inl ⟨einval, 224, .inl ⟨⟨zero, nine⟩, rfl, rfl⟩⟩)

end Kernel.Proofs.Direct.SlotModel.ProcessKill
