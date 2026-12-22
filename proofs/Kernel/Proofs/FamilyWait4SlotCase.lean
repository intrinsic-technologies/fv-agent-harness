import Kernel.Proofs.FamilyWait4SlotPlan
import Kernel.Proofs.FamilyWait4PhysicalCase

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.FamilyWait4 (Stack)
open Kernel.Proofs.Direct.SlotModel.Schedule (roundSlot retrySp)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {n k : Nat}
  {b : PlatformState} {J : Addr → UInt8 → Prop} {R : Resume.Post}

theorem waitTicksAtPairedS (base : PlatformState)
    (path : Resume.PlanCost e sig
      (CodeCheck (fun _ => False) J w e sig (WithRx (WaitKcS True (fun _ => False) J w e sig))) n k b R)
    (hm : restricted w b.cpu.external) (hw : valid w)
    (dma : ∀ p v, J p v → ¬ Direct.HighCert.Dma p)
    (nic : ∀ p v, J p v → ¬ NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w p) :
    Resume.PlanCost e sig (fun t a c o => CodeCheck (fun _ => False) J w e sig
      (WithRx (WaitKcS True (fun _ => False) J w e sig)) t a c o ∧ ParkPaired w e sig base t a c o) n k b (fun l c =>
      (Span e sig (CodeCheck (fun _ => False) J w e sig (WithRx (WaitKcS True (fun _ => False) J w e sig))) k b l c ∧
        k + n ≤ l ∧ R l c) ∧ restricted w c.cpu.external) := by
  have carried := costCarry (X := fun t a _ _ => BootPair.ModelReplay w e sig t a)
    (H := fun _ y => restricted w y.cpu.external) path.history hm
    (fun _ chk cur => ⟨chk.1.1.1.modelReplay cur,chk.1.1.1.retain cur⟩)
  exact carried.map (Q := fun t a c o => CodeCheck (fun _ => False) J w e sig
      (WithRx (WaitKcS True (fun _ => False) J w e sig)) t a c o ∧ ParkPaired w e sig base t a c o) fun _ _ _ _ _ hit =>
    ⟨hit.1,⟨⟨⟨⟨hit.1.1.1.1.priv.1,hit.1.1.1.2,hit.1.1.1.1.run,hit.2,.inl hit.1.1.1.1.live.uart⟩,
      trap_guard_at hit.1.1.1.1
        (hit.1.1.2.1.dropSlot.elim (fun t => t.2 trivial) (fun ⟨_,f⟩ => f.1.2 trivial))⟩,
      hit.1.1.2.1.dropSlot.elim
        (fun t => park_step hit.1.1.1.1 hw (fun p v mem hp => t.1.1 p v mem (ParkKeep.phys hp))
          hit.1.2 t.1.2 dma nic)
        (fun ⟨r,f⟩ => freeStep hit.1.1.1.1 hw
          (fun p v mem hp => f.1.1.1 p v mem ⟨ParkKeep.phys hp.park,freeKeep_away hp r⟩)
          f.2.2 hit.1.2 f.1.1.2 dma nic)⟩,
      CodeCheck.paired hit.1⟩⟩

def WaitParkTickS (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState)
    (i : Fin 16) : Check := fun t a c o =>
  CodeCheck (fun _ => False) (UserCopy.Bulk.slotStores true i) w e sig
    (WithRx (WaitKcS True (fun _ => False) (UserCopy.Bulk.slotStores true i) w e sig)) t a c o ∧
    RunGuardCold.StrongParkTick w e sig b t a c o

end Kernel.Proofs.Direct.SlotModel.SysTransition
