import Kernel.Proofs.FamilyWait4SlotCase
import Kernel.Proofs.FamilyWait4Case

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.SlotModel.Schedule (roundSlot retrySp)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}

theorem waitParkCaseTypedSKeep {b x a : PlatformState} {u : Option (Fin 16)} {ret : Addr}
    {idle flag : Bool} {first n k j : Nat}
    (h : RunGuardCold.ParkHandler w e sig b u ret idle first n flag k x j a)
    (nr : procWord (roundSlot first n) x.cpu.external 14 = 24)
    (slot : roundSlot first n ≠ 0 ∨ (Kill.pidWord (view a).ram (roundSlot first n) = 1 ∧
      ∀ v : Fin 16, Kill.stateWord (view a).ram v ≠ 0 → Kill.parentWord (view a).ram v ≠ 1)) :
    ∃ m, 0 < m ∧ Resume.PlanCost e sig (WaitParkTickS w e sig b (roundSlot first n)) m j a
      (fun l c => RunGuardCold.ParkReturn w e sig b u ret idle flag 24 j a m l c ∧
        Frame (Kept0 (retrySp idle) a.cpu.external) a.cpu.external c.cpu.external) := by
  have hw : valid w := h.facts.boot.1
  have dma : ∀ p v, UserCopy.Bulk.slotStores true (roundSlot first n) p v → ¬ Direct.HighCert.Dma p :=
    fun p v hit => HighCert.slot_away p v hit
  have nic : ∀ p v, UserCopy.Bulk.slotStores true (roundSlot first n) p v → ¬ NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w p :=
    fun _ _ hit => slotNic hw hit
  obtain ⟨m,pos,raw⟩ := waitRawPlanS h nr slot
  have tk := waitTicksAtPairedS b raw.history h.facts.available hw dma nic
  have tk2 := Schedule.carry_prior tk.history h.facts.prior
  refine ⟨m,pos,(tk2.map fun _ _ _ _ _ hit => ⟨hit.1,hit.2.1.tick,hit.2.2⟩).weaken ?_⟩
  rintro l c ⟨⟨sp,le,⟨⟨_,_,⟨_,_,⟨⟨_,res⟩,kcc⟩⟩⟩,_⟩⟩,pr⟩
  refine ⟨waitParkReturn h (sp.map fun _ _ _ _ _ hit => hit.2.1.tick) le res pr
    (ParkRich.mxcsr (sp.map fun _ _ _ _ _ hit => hit.2.1)) (waitOriginAt h res kcc),?_⟩
  obtain ⟨_,_,_,_,_,_,y,⟨z,done,sh⟩,_,stable⟩ := res
  exact waitActual hw (.inr (retrySp.choice idle)) done sh stable

end Kernel.Proofs.Direct.SlotModel.SysTransition
