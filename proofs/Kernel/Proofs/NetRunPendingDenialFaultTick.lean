import Kernel.Proofs.NetRunPendingDenialFaultScan
import Kernel.Proofs.UserFaultCommons
import Kernel.Proofs.UserFaultSurvivorRestoreReturns
import Kernel.Proofs.RunGuardFaultRestoreFacts
import Kernel.Proofs.ScheduleRunParkRoot
import Kernel.Proofs.RunGuardRecurringTrap
import Kernel.Proofs.RunServiceFaultDecision
import Kernel.Proofs.RunGuardFaultRejectNext

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions
open Assembly.Slice (StrongTick)
open SlotModel
open SlotModel.FaultDispatch (IdleControl ProtectedFiles RestoreTick SavedStep)
open SlotModel.FaultDispatch.RolesCut (TrapScanStep)
open SlotModel.FaultDispatch.PrepCleanup (CleanTick RichStep)
open RunService (GuardedCpu)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c : PlatformState} {t : Nat} {o : StepObs}

def FaultTick (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) : Check := fun t a c o =>
  LandFiles w e sig t a c o ∨ DispatchFiles w e sig t a c o ∨
  (∃ d i, ReleaseTick w e sig d i t a c o) ∨ CleanTick w e sig b t a c o ∨
  TrapScanStep w e sig t a c o ∨ ProtectedFiles w e sig t a c o ∨
  IdleControl w e sig t a c o ∨ (∃ u, SlotModel.FaultDispatch.PrepCleanup.RootRich w e sig u t a c o) ∨
  (∃ v, RestoreTick w e sig v t a c o) ∨ (∃ v fw, SavedStep w e sig v fw t a c o) ∨
  FreshTrapStrongStep w e sig t a c o ∨ RichStep w e sig t a c o ∨
  (∃ g i, RejectDecisionTick w e sig b g i t a c o)

namespace FaultTick

theorem land (h : LandFiles w e sig t a c o) : FaultTick w e sig b t a c o := by
  unfold FaultTick; exact .inl h
theorem dispatch (h : DispatchFiles w e sig t a c o) : FaultTick w e sig b t a c o := by
  unfold FaultTick; exact .inr (.inl h)
theorem install {v : Fin 16} (h : RestoreTick w e sig v t a c o) : FaultTick w e sig b t a c o := by
  unfold FaultTick; exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨v,h⟩))))))))
theorem saved {v : Fin 16} {fw : Addr} (h : SavedStep w e sig v fw t a c o) :
    FaultTick w e sig b t a c o := by
  unfold FaultTick
  exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨v,fw,h⟩)))))))))
theorem fresh (h : FreshTrapStrongStep w e sig t a c o) : FaultTick w e sig b t a c o := by
  unfold FaultTick
  exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl h))))))))))
theorem rich (h : RichStep w e sig t a c o) : FaultTick w e sig b t a c o := by
  unfold FaultTick
  exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl h)))))))))))
theorem reject {g : PlatformState} {i : Fin 16} (h : RejectDecisionTick w e sig b g i t a c o) :
    FaultTick w e sig b t a c o := by
  unfold FaultTick
  exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨g,i,h⟩)))))))))))

end FaultTick

theorem idleGuarded (hw : valid w) (h : IdleControl w e sig t a c o) : GuardedCpu w e sig t a c o :=
  RunService.GuardedCpu.control hw h.1

theorem rootGuarded (hw : valid w) {u : Option (Fin 16)}
    (h : SlotModel.FaultDispatch.PrepCleanup.RootRich w e sig u t a c o) : GuardedCpu w e sig t a c o :=
  parkRootDevice hw h.1.1.1 h.1.2.2

theorem richGuarded (hw : valid w) (h : RichStep w e sig t a c o) : GuardedCpu w e sig t a c o :=
  RunService.GuardedCpu.cleanup hw (.trap h.1.1.1) (RunService.FlagSkip.ofBefore h.1.2.2)

theorem releaseGuarded (hw : valid w) {d : PlatformState} {i : Fin 16}
    (h : ReleaseTick w e sig d i t a c o) : GuardedCpu w e sig t a c o :=
  RunService.GuardedCpu.cleanup hw (.trap h.1.1.1) (RunService.FlagSkip.ofBefore h.1.2.2)

theorem cleanGuarded (hw : valid w) (h : CleanTick w e sig b t a c o) : GuardedCpu w e sig t a c o :=
  RunService.GuardedCpu.cleanup hw h.1.1 (RunService.FlagSkip.ofBefore h.2.2.1)

theorem scanGuarded (hw : valid w) (h : TrapScanStep w e sig t a c o) : GuardedCpu w e sig t a c o :=
  RunService.GuardedCpu.cleanup hw (.trap h.1.1.1) (RunService.FlagSkip.ofBefore h.1.2.2.2)

theorem FaultTick.strong (h : FaultTick w e sig b t a c o) (edge : Edge e sig t a c o) :
    StrongTick w e sig b t a c o := by
  unfold FaultTick at h
  rcases h with h | h | ⟨d,i,h⟩ | h | h | h | h | ⟨u,h⟩ | ⟨v,h⟩ | ⟨v,fw,h⟩ | h | h | ⟨g,i,h⟩
  · exact ⟨⟨⟨FaultDispatch.stubTick h.1.1.1.1.1 h.1.1.2,KeyHandoff.landing_user h.1.1.1.1.1⟩,
      .quiet h.1.1.1.1.2 h.1.1.1.1.1.live.quiet.2.2⟩,
      RunIngress.PairedAll.any (.inl (.inr (.inr (.inl h.1.1.1.1.1))))⟩
  · exact cleanupEdges (b := b) (.trap h.1.1.1.1)
      (SlotModel.FaultDispatch.ProtectedControl.checked h.1) h.1.1.1.2.1
  · exact avoidTrapEdges (b := b) h
  · exact cleanEdges (b := b) h
  · exact TrapReturnStep.edges (b := b) (.inl h)
  · exact cleanupEdges (b := b) (.trap h.1.1.1.1)
      (SlotModel.FaultDispatch.ProtectedControl.checked h.1) h.1.1.1.2.1
  · exact idleEdges (b := b) h
  · exact parkRootStrong h
  · exact SlotModel.FaultDispatch.RestoreTick.strong h edge b
  · exact SlotModel.FaultDispatch.SavedStep.strong h b
  · exact FreshTrapStrongStep.strong h b
  · exact SlotModel.FaultDispatch.PrepCleanup.RichStep.strong h b
  · exact RejectDecisionTick.strong h

theorem FaultTick.guarded (hw : valid w) (h : FaultTick w e sig b t a c o) :
    GuardedCpu w e sig t a c o := by
  unfold FaultTick at h
  rcases h with h | h | ⟨d,i,h⟩ | h | h | h | h | ⟨u,h⟩ | ⟨v,h⟩ | ⟨v,fw,h⟩ | h | h | ⟨g,i,h⟩
  · exact trapService hw h.1.1.1.1
  · exact RunService.GuardedCpu.protectedTrap hw h.1.1.1
  · exact releaseGuarded hw h
  · exact cleanGuarded hw h
  · exact scanGuarded hw h
  · exact RunService.GuardedCpu.protectedTrap hw h.1.1.1
  · exact idleGuarded hw h
  · exact rootGuarded hw h
  · rcases h with s | r
    · exact (restoreSetupEdge hw s).1.1
    · exact rootGuarded hw r
  · exact SlotModel.FaultDispatch.SavedStep.guarded hw h
  · rcases h with r | s
    · exact richGuarded hw r
    · exact s.tick.guarded hw
  · exact richGuarded hw h
  · rcases h with ((rel | cln) | (scn | idl)) | r
    · exact releaseGuarded hw rel
    · exact cleanGuarded hw cln
    · exact scanGuarded hw scn
    · exact idleGuarded hw idl
    · exact rootGuarded hw r

end Kernel.Proofs.Direct.RunGuardCold
