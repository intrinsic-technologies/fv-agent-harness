import Kernel.Proofs.ProcessSwitchServiceNetRandomTrack

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.RandomRow
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.PageTable
open Kernel.Proofs.Direct.SlotModel.SysTransition (CodeCheck WithRx TameKcS)
open Kernel.Proofs.Direct.SlotModel.StackCopy (PhysKeep)
open Kernel.Proofs.Direct.RandomRun (capped)
open ProcessSwitch.ServiceNet (randomTick)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {a : PlatformState} {j : Nat} {p : Addr}

theorem randomBody (hw : valid w) (he : EnvValid c6iMetalLayout e)
    (inp : EntryInputs w e 0 a)
    (reg : (c6iMetalLayout.slotRange 0).contains p)
    (off : ∀ d, d < capped (view a).regs[2] →
      ¬ userByteAddress a.cpu.external 0 ((view a).regs[6].toNat+d) true p) :
    ∃ n, Resume.PlanCost e sig (fun k b c o =>
      RandomTick 0 w e sig k b c o ∧ peek c.cpu.external p = peek b.cpu.external p) n j a
      (fun _ c => HighCert.TrapResult (fun _ => False) w e a (Direct.RandomRun.Answer 0 (view a)) c ∧
        Direct.SysTransition.kernelCode c.cpu.CS) := by
  let J := fun q v => RandomRun.UserWrite 0 q v ∧ q ≠ p
  have safe : HighCert.Protects w J := fun q v h => RandomRun.protects hw 0 q v h.1
  have path : ∃ n, HighCert.ATrackS w ((0 : Fin 16) ≠ 0) PhysKeep (fun _ => False)
      J n (view a) (Direct.RandomRun.Answer 0 (view a)) := by
    by_cases ok : Direct.RandomRun.permission (view a).ram 0 (view a).regs[6] (view a).regs[2] = 0
    · obtain ⟨n,run⟩ :=
        StackCopyS.Local.Kernel.Proofs.Direct.SlotModel.HighCert.randomJournalTrack (J := J) hw ok
      refine ⟨n,run inp.args inp.present inp.tree inp.backed ?_⟩
      intro d hd q v hit
      exact ⟨RandomRun.userWrite hit v,fun eq => off d hd (eq ▸ hit)⟩
    obtain ⟨n,run⟩ :=
      StackCopyS.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.PhysX.Kernel.Proofs.Direct.SlotModel.StackCopy.PhysTrack.RandomRun.accessDenied
        (w := w) (C := (0 : Fin 16) ≠ 0) (D := fun _ => False) (J := J) ok
    exact ⟨n,(run inp.args).weaken fun _ d => Direct.RandomRun.deniedAnswer 0 d⟩
  obtain ⟨n,run⟩ := path
  refine ⟨n,?_⟩
  refine ((SysTransition.followCodeXK (I := fun _ _ => True)
    (SysTransition.ATrackS.trapCodeS (e := e) (sig := sig) run)
    (Trap.handler (sig := sig) he) inp.ready inp.segments (.refl _) (.refl _) safe
    Direct.HighCert.Policy.none trivial
    (fun h => SysTransition.TameKcS.pause h fun _ hp => HighCert.stackPhysKeep_nmi hp)
    inp.cs).map (fun _ _ _ _ _ hit =>
      randomTick (J := J) hw reg (fun _ _ h => h.1) (fun _ h => h.2 rfl) hit)).weaken ?_
  rintro _ _ ⟨⟨_,res⟩,cs⟩
  exact ⟨res,cs⟩

end Kernel.Proofs.Direct.SlotModel.RandomRow
