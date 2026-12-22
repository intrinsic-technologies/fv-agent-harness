import Kernel.Proofs.LoaderBoundaryColdPlan
import Kernel.Proofs.SlotModelKernel

namespace Kernel.Proofs.Direct.LoaderBoundary
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b c : PlatformState} {i j : Nat} {o : StepObs}

theorem systemFixed (same : fixedPart c.cpu = fixedPart b.cpu) :
    UserState.Preserves b.cpu c.cpu := by
  let z := { c with cpu := { c.cpu with external := b.cpu.external } }
  have eq : fixedPart z.cpu = fixedPart b.cpu := same
  have regs := (SlotModel.Kept.ofFixed (b := b) (c := z) eq (Frame.refl _)).regs
  exact ⟨regs.registers,regs.pat,regs.deft,regs.fixed,regs.base,regs.mask,regs.mxcsrMask⟩

variable [Kernel.Proofs.NetworkConfig]

theorem systemPaused (h : Console.Pause w e sig i b c o) :
    UserState.Preserves (raiseSignal (sig i) b).cpu c.cpu ∧
      SlotModel.DataKept (raiseSignal (sig i) b) c := by
  cases h with
  | enter _ trip =>
    constructor
    · rw [trip.enter.cpu]
      exact ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · constructor <;> rw [trip.enter.cpu] <;> rfl
  | leave _ trip =>
    constructor
    · rw [trip.leave.cpu]
      exact ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · constructor <;> rw [trip.leave.cpu] <;> rfl

theorem ColdEvidence.registers (step : ColdEvidence w e sig i b c o)
    (edge : Edge e sig i b c o) :
    UserState.Preserves (raiseSignal (sig i) b).cpu c.cpu ∧
      SlotModel.DataKept (raiseSignal (sig i) b) c := by
  suffices fixedPart c.cpu = fixedPart (raiseSignal (sig i) b).cpu ∨
      Console.Pause w e sig i b c o from
    this.elim (fun eq => ⟨systemFixed eq,.fixed eq⟩) systemPaused
  rcases step.1.1.1.2 with (⟨_,_,iss⟩ | pause) | high
  · left
    obtain ⟨eq,_⟩ := PlatformStepResult.next.inj (iss.uniform.1.retire.symm.trans edge)
    rw [← eq]
    exact iss.raw.fixed
  · exact .inr pause
  cases high with
  | enter pre trip => exact .inr (.enter pre.toReady trip)
  | leave pre trip => exact .inr (.leave pre.toReady trip)
  | issue step =>
    obtain ⟨_,iss,svc⟩ := step.bus
    exact .inl (iss.fixed svc)

theorem coldSystem (path : Span e sig (ColdEvidence w e sig) i b j c) :
    (UserState.System b.cpu → UserState.System c.cpu) ∧ SlotModel.DataKept b c := by
  refine path.fold (fun _ u =>
    (UserState.System b.cpu → UserState.System u.cpu) ∧ SlotModel.DataKept b u)
    ⟨id,.refl _⟩ ?_
  rintro k x y obs ⟨sys,data⟩ edge step
  obtain ⟨regs,keep⟩ := step.registers edge
  exact ⟨fun h => ((sys h).transfer (SlotModel.Kept.raise x (sig k)).regs).transfer regs,
    (data.trans (.raise x (sig k))).trans keep⟩

end Kernel.Proofs.Direct.LoaderBoundary
