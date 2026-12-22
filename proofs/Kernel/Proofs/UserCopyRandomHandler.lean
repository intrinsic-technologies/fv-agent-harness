import Kernel.Proofs.UserCopyRandomTrack
import Kernel.Proofs.UserCopyCallerSite
import Kernel.Proofs.UserCopyCallerPlanReplay
import Kernel.Proofs.VisitRandomCallPaired

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.RandomRow
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.SlotModel.SysTransition (CodeCheck WithRx TameKcS)
open Kernel.Proofs.Direct.SlotModel.StackCopy (PhysKeep)
open Kernel.Proofs.Direct.SlotModel.RandomRun (UserWrite)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {m : Ram} {i : Fin 16} {va raw : Addr}

theorem deniedTrapU (hw : valid w) (he : EnvValid c6iMetalLayout e)
    (bad : Direct.RandomRun.permission m i va raw ≠ 0) :
    ∃ n, ∀ {j : Nat} {a : PlatformState} {x : View}, Direct.RandomRun.Args m i va raw x →
      HighCert.Ready w e a → Trap.Segments a → HighCert.Matches (fun _ => False) x (view a) →
      Frame (Resume.StableByte w) x.ram a.cpu.external → Direct.SysTransition.kernelCode a.cpu.CS →
      CopyGuard.Caller.PlanCost (CopyGuard.Caller.handler i) e sig (RandomTick i w e sig) n j a
        (fun _ c => HighCert.TrapResult (fun _ => False) w e a (Direct.RandomRun.Answer i x) c ∧
          Direct.SysTransition.kernelCode c.cpu.CS) := by
  obtain ⟨n,run⟩ :=
    StackCopyU.Local.Kernel.Proofs.Direct.SlotModel.StackCopyS.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.PhysX.Kernel.Proofs.Direct.SlotModel.StackCopy.PhysTrack.RandomRun.accessDenied
      (P := CopyGuard.Entry i) (w := w) (C := i ≠ 0) (D := fun _ => False) (J := UserWrite i) bad
  refine ⟨n,fun args ready seg same fr kc => ?_⟩
  refine (SysTransition.followCodeUK (I := fun _ _ => True)
    (SysTransition.ATrackUS.trapCodeS (e := e) (sig := sig) ((run args).weaken
      fun _ d => Direct.RandomRun.deniedAnswer i d))
    (Trap.handler (sig := sig) he) ready seg same fr (RandomRun.protects hw i)
    Direct.HighCert.Policy.none trivial
    (fun p => SysTransition.TameKcS.pause p fun _ hp => HighCert.stackPhysKeep_nmi hp) kc
    (CopyGuard.Caller.trap (Trap.handler he))).weaken ?_
  rintro _ _ ⟨⟨_,res⟩,cs⟩
  exact ⟨res,cs⟩

theorem grantedTrapU (hw : valid w) (he : EnvValid c6iMetalLayout e)
    (ok : Direct.RandomRun.permission m i va raw = 0) :
    ∃ n, ∀ {j : Nat} {a : PlatformState} {x : View}, Direct.RandomRun.Args m i va raw x →
      Direct.Present x.ram → UserState.Tree x.ram i → UserRun.SlotBacked x.ram i →
      HighCert.Ready w e a → Trap.Segments a → HighCert.Matches (fun _ => False) x (view a) →
      Frame (Resume.StableByte w) x.ram a.cpu.external → Direct.SysTransition.kernelCode a.cpu.CS →
      CopyGuard.Caller.PlanCost (CopyGuard.Caller.handler i) e sig (RandomTick i w e sig) n j a
        (fun _ c => HighCert.TrapResult (fun _ => False) w e a (Direct.RandomRun.Answer i x) c ∧
          Direct.SysTransition.kernelCode c.cpu.CS) := by
  obtain ⟨n,run⟩ :=
    Kernel.Proofs.CopyTrack.Kernel.Proofs.Direct.SlotModel.StackCopyS.Local.Kernel.Proofs.Direct.SlotModel.HighCert.randomGrantedTrack (w := w) hw ok
  refine ⟨n,fun args present tree backed ready seg same fr kc => ?_⟩
  refine (SysTransition.followCodeUK (I := fun _ _ => True)
    (SysTransition.ATrackUS.trapCodeS (e := e) (sig := sig) (run args present tree backed))
    (Trap.handler (sig := sig) he) ready seg same fr (RandomRun.protects hw i)
    Direct.HighCert.Policy.none trivial
    (fun p => SysTransition.TameKcS.pause p fun _ hp => HighCert.stackPhysKeep_nmi hp) kc
    (CopyGuard.Caller.trap (Trap.handler he))).weaken ?_
  rintro _ _ ⟨⟨_,res⟩,cs⟩
  exact ⟨res,cs⟩

end Kernel.Proofs.Direct.SlotModel.RandomRow

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

caller_plan [
  Kernel.Proofs.Direct.SlotModel.RandomRow.deniedTrap => Kernel.Proofs.Direct.SlotModel.RandomRow.deniedTrapU,
  Kernel.Proofs.Direct.SlotModel.RandomRow.grantedTrap => Kernel.Proofs.Direct.SlotModel.RandomRow.grantedTrapU
] in Kernel.Proofs.Direct.SlotModel.RandomRow.bodyPaired
