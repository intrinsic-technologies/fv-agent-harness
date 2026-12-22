import Kernel.Proofs.SlotPhysCopyPlan
import Kernel.Proofs.NicAdminMacCopySRead
import Kernel.Proofs.NicAdminMacTrapSlot
import Kernel.Proofs.SysTransitionSlotEdgeGuard
import Kernel.Proofs.NicAdminMacTrapXK
import Kernel.Proofs.SlotPhysPlan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.HighCert
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
tames_read SlotModel.StackCopy.PhysX.Kernel.Proofs.Direct.SlotModel.StackCopy.PhysTrack.RandomRun.accessDenied
omit [Kernel.Proofs.NetworkConfig] in
theorem _root_.Kernel.Proofs.Direct.SlotModel.StackCopyS.Local.Kernel.Proofs.Direct.SlotModel.HighCert.ATrackX.withPresent
    {w : InitialWorld} {C : Prop} {K D : Addr → Prop} {J : Addr → UInt8 → Prop} {n : Nat}
    {y : View} {Q : View → Prop}
    (run : ATrackS w C K D J n y Q) (p : Direct.Present y.ram) :
    ATrackS w C K D J n y (fun z => Q z ∧ Direct.Present z.ram) := by
  induction run with
  | done a => exact .done ⟨a,p⟩
  | @issue _ u _ _ op site pc guard st tm _ ih =>
    exact .issue site pc guard st tm fun sample => ih sample ((op.eval u sample).write.present p)
  | @memory _ u _ _ op site pub slot off pc guard log st tm _ ih =>
    exact .memory site pub slot off pc guard log st tm fun sample =>
      ih sample ((op.eval u sample).write.present p)

tames_read SlotModel.HighCert.randomGrantedTrack
end Kernel.Proofs.Direct.SlotModel.HighCert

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

abbrev RandomTick (i : Fin 16) (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  CodeCheck (fun _ => False) (UserWrite i) w e sig
    (WithRx (TameKcS (i ≠ 0) PhysKeep (fun _ => False) (UserWrite i) w e sig))

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {m : Ram} {i : Fin 16} {va raw : Addr}

theorem deniedTrap (hw : valid w) (he : EnvValid c6iMetalLayout e)
    (bad : Direct.RandomRun.permission m i va raw ≠ 0) :
    ∃ n, ∀ {j : Nat} {a : PlatformState} {x : View}, Direct.RandomRun.Args m i va raw x →
      HighCert.Ready w e a → Trap.Segments a → HighCert.Matches (fun _ => False) x (view a) →
      Frame (Resume.StableByte w) x.ram a.cpu.external → Direct.SysTransition.kernelCode a.cpu.CS →
      Resume.PlanCost e sig (RandomTick i w e sig) n j a
        (fun _ c => HighCert.TrapResult (fun _ => False) w e a (Direct.RandomRun.Answer i x) c ∧
          Direct.SysTransition.kernelCode c.cpu.CS) := by
  obtain ⟨n,run⟩ :=
    StackCopyS.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.PhysX.Kernel.Proofs.Direct.SlotModel.StackCopy.PhysTrack.RandomRun.accessDenied
      (w := w) (C := i ≠ 0) (D := fun _ => False) (J := UserWrite i) bad
  refine ⟨n,fun args ready seg same fr kc => ?_⟩
  refine (SysTransition.followCodeXK (I := fun _ _ => True)
    (SysTransition.ATrackS.trapCodeS (e := e) (sig := sig) ((run args).weaken
      fun _ d => Direct.RandomRun.deniedAnswer i d))
    (Trap.handler (sig := sig) he) ready seg same fr (RandomRun.protects hw i)
    Direct.HighCert.Policy.none trivial
    (fun p => SysTransition.TameKcS.pause p fun _ hp => HighCert.stackPhysKeep_nmi hp) kc).weaken ?_
  rintro _ _ ⟨⟨_,res⟩,cs⟩
  exact ⟨res,cs⟩

theorem grantedTrap (hw : valid w) (he : EnvValid c6iMetalLayout e)
    (ok : Direct.RandomRun.permission m i va raw = 0) :
    ∃ n, ∀ {j : Nat} {a : PlatformState} {x : View}, Direct.RandomRun.Args m i va raw x →
      Direct.Present x.ram → UserState.Tree x.ram i → UserRun.SlotBacked x.ram i →
      HighCert.Ready w e a → Trap.Segments a → HighCert.Matches (fun _ => False) x (view a) →
      Frame (Resume.StableByte w) x.ram a.cpu.external → Direct.SysTransition.kernelCode a.cpu.CS →
      Resume.PlanCost e sig (RandomTick i w e sig) n j a
        (fun _ c => HighCert.TrapResult (fun _ => False) w e a (Direct.RandomRun.Answer i x) c ∧
          Direct.SysTransition.kernelCode c.cpu.CS) := by
  obtain ⟨n,run⟩ :=
    StackCopyS.Local.Kernel.Proofs.Direct.SlotModel.HighCert.randomGrantedTrack (w := w) hw ok
  refine ⟨n,fun args present tree backed ready seg same fr kc => ?_⟩
  refine (SysTransition.followCodeXK (I := fun _ _ => True)
    (SysTransition.ATrackS.trapCodeS (e := e) (sig := sig) (run args present tree backed))
    (Trap.handler (sig := sig) he) ready seg same fr (RandomRun.protects hw i)
    Direct.HighCert.Policy.none trivial
    (fun p => SysTransition.TameKcS.pause p fun _ hp => HighCert.stackPhysKeep_nmi hp) kc).weaken ?_
  rintro _ _ ⟨⟨_,res⟩,cs⟩
  exact ⟨res,cs⟩

end Kernel.Proofs.Direct.SlotModel.RandomRow
