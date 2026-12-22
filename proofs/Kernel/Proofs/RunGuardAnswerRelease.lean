import Kernel.Proofs.FsSyscallReleaseAvoid
import Kernel.Proofs.RunGuardAnswerSweep
import Kernel.Proofs.RunGuardAnswerRoute

namespace Kernel.Proofs.Direct.RunGuardCold
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions
open SlotModel (ReleaseVisit)
open SlotModel.FaultDispatch.RolesCut (span_le)
open SlotModel.FsRecovery.Close (Retains UsedAt NoAllocationOn ReleaseP)
open RunService (FlagSkip)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {y c d : PlatformState} {i : Fin 16} {l j : Nat} {P Q : Check}

theorem AnswerSweep.pair (actual : Span e sig P l y j c) (logged : Span e sig Q l y j d) :
    c = d ∧ Span e sig (fun t a f o => P t a f o ∧ Q t a f o) l y j c := by
  induction actual generalizing d with
  | zero =>
    cases logged with
    | zero => exact ⟨rfl,.zero _ _⟩
    | snoc pre _ _ => have := span_le pre; omega
  | snoc pre edge step ih =>
    cases logged with
    | zero => have := span_le pre; omega
    | snoc earlier other hit =>
      obtain ⟨rfl,path⟩ := ih earlier
      obtain ⟨rfl,rfl⟩ := PlatformStepResult.next.inj (edge.symm.trans other)
      exact ⟨rfl,path.snoc edge ⟨step,hit⟩⟩

variable [Kernel.Proofs.NetworkConfig]

theorem AnswerSweep.ofSpan (visit : ReleaseVisit w e sig i i 0x123ff00 0x200dc1 l y j c)
    (kept : Retains y.cpu.external c.cpu.external)
    (path : Span e sig Q l y j c)
    (project : ∀ {t a f o}, Q t a f o →
      Frame Registry.roleBytes a.cpu.external f.cpu.external ∧ Registry.PC.skip a ∧
      NoAllocationOn (UsedAt c.cpu.external) a.cpu.external f.cpu.external ∧
      FlagSkip e sig t a f o) : AnswerSweep w e sig i l y j c := by
  refine ⟨visit,kept,?_,?_⟩
  · apply path.map
    intro _ _ _ _ _ h
    obtain ⟨fr,skip,pipes,_⟩ := project h
    exact ⟨.inl fr,skip,pipes⟩
  · exact (pair visit.steps path).2.map fun _ _ _ _ _ h => ⟨h.1,(project h.2).2.2.2⟩

theorem AnswerSweep.ofFrames (visit : ReleaseVisit w e sig i i 0x123ff00 0x200dc1 l y j c)
    (kept : Retains y.cpu.external c.cpu.external)
    (path : Span e sig Q l y j c)
    (project : ∀ {t a f o}, Q t a f o →
      Frame (ReleaseP (UsedAt c.cpu.external)) a.cpu.external f.cpu.external ∧
      Registry.PC.skip a ∧ RunMac.BeforeStore e (raiseSignal (sig t) a)) :
    AnswerSweep w e sig i l y j c := by
  apply ofSpan visit kept path
  intro t a f o h
  obtain ⟨fr,skip,safe⟩ := project h
  exact ⟨fr.mono fun _ hp => .inl hp,skip,
    .ofFrame (fr.mono fun _ hp => .inr hp),.ofBefore safe⟩

end Kernel.Proofs.Direct.RunGuardCold
