import Kernel.Proofs.ProcessOutScheduleChoiceSpec

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessOutside.ScheduleProof
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open RunGuardCold
open SlotModel.Schedule (stateWord HeldBytes)
set_option autoImplicit false
set_option maxRecDepth 8192

def InstallWithFrames (R : Relation) : Prop :=
  ∀ {w e sig b u ret k x i t}, ParkFacts w e sig b u ret false k x →
    stateWord x.cpu.external i = 1 → ParkChoice i ret (view x) → k ≤ t →
    (R (traceWith e sig b) k t ∧ (traceWith e sig b t).cpu.CPL = 0) ∨
      ∃ l y, k < l ∧ l < t ∧ R (traceWith e sig b) k l ∧
        (∀ v, Frame (HeldBytes v) x.cpu.external y.cpu.external) ∧ Landing w e sig b i ret l y

theorem installCutOf {R : Relation} (h : InstallWithFrames R) : InstallCutOf R := by
  intro w e sig b u ret k x i t p run pick le
  rcases h p run pick le with done | ⟨l,y,kl,lt,head,_,land⟩
  · exact .inl done.1
  exact .inr ⟨l,y,kl,lt,head,land⟩

end Kernel.Proofs.Direct.ProcessOutside.ScheduleProof
