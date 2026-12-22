import Kernel.Proofs.UserFaultLeafLoadReturn
import Kernel.Proofs.RunGuardPhysicalTrapLocal

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open NetRun.DenialVisit (AtCut PhysicalPlan PhysicalTick VisitInvariant ServiceCut Waiting
  installWaiting)
open SlotModel.Schedule (stateWord LoadSite modeAddr)
open SlotModel.SysTransition (CanResume procWord)
open SlotModel.FaultDispatch (RestorePoint Context SavedReturn)
open Registry.PC.ReturnJournal (Extra)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b : PlatformState}
  {α : Sort _} {T : α → Check}

theorem KnownFacts.ex (f : ∀ x, KnownFacts w e sig b (T x)) :
    KnownFacts w e sig b (fun k a c o => ∃ x, T x k a c o) where
  check hw he edge step := by
    obtain ⟨x,s⟩ := step
    exact (f x).check hw he edge s
  frame hw step := by
    obtain ⟨x,s⟩ := step
    exact (f x).frame hw s
  guard hb edge step := by
    obtain ⟨x,s⟩ := step
    exact (f x).guard hb edge s
  rx step := by
    obtain ⟨x,s⟩ := step
    exact (f x).rx s
  rows hw step := by
    obtain ⟨x,s⟩ := step
    exact (f x).rows hw s
  parents hw step := by
    obtain ⟨x,s⟩ := step
    exact (f x).parents hw s
  family hw step := by
    obtain ⟨x,s⟩ := step
    exact (f x).family hw s

def LoadTick (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (v : Fin 16) : Check :=
  fun k a c o => FaultInstallStep w e sig v k a c o ∨ FreshReturn w e sig k a c o ∨
    (∃ fw, SavedReturn w e sig v fw k a c o) ∨ (∃ fw, ReturnLog.Saved Extra w e sig v fw k a c o) ∨
    FaultRichTick w e sig k a c o ∨ (∃ g, TrapReapOccupied w e sig g v k a c o)

theorem loadFacts {v : Fin 16} : KnownFacts w e sig b (LoadTick w e sig v) :=
  (installFacts.known fun s => (SlotModel.FaultDispatch.RestoreTick.roles
      (FaultInstallStep.restore s)).2).or
  ((freshReturnFacts.known fun s => Or.elim s
      (fun r => (SlotModel.FaultDispatch.InstallTick.roles
        (SlotModel.FaultDispatch.InstallTick.ofRich r.1.1)).2) (fun t => t.1.tick.skip)).or
  ((KnownFacts.ex fun _ => savedReturnFacts.known fun s => Or.elim s
      (fun r => (SlotModel.FaultDispatch.InstallTick.roles
        (SlotModel.FaultDispatch.InstallTick.ofRich r.1.1)).2) (fun t => t.1.skip)).or
  ((KnownFacts.ex fun _ => savedKnown).or
  ((richFacts.known fun s => (SlotModel.FaultDispatch.InstallTick.roles
      (SlotModel.FaultDispatch.InstallTick.ofRich s.1)).2).or
  (KnownFacts.ex fun _ => reapKnown)))))

variable {z f : PlatformState} {q l : Nat} {v : Fin 16} {ret : Addr}

def LevelPost (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (b z : PlatformState)
    (q : Nat) : Resume.Post := fun t y =>
  (FaultAnswer w e sig b z q t y ∨
    ∃ u, alive y < alive z ∧ WaitingScan w e sig b t y none 0x2071d0 ∧ Context w e y ∧
      LoadSite u y ∧ memLoad y.cpu.external 0x123ff48 64 = 0x2071d0 ∧
      stateWord y.cpu.external u = 1 ∧
      ∀ {l' y'}, t ≤ l' → FaultAnswer w e sig b y t l' y' → FaultAnswer w e sig b z q l' y') ∧
  ServiceCut (traceWith e sig b) t ∧ RankedVisitInputs y

end Kernel.Proofs.Direct.RunGuardCold
