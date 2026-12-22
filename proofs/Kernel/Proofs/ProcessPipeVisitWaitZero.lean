import Kernel.Proofs.ProcessSwitchRetryZero

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.SlotModel.Schedule (roundSlot retrySp)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b x a : PlatformState}
  {u : Option (Fin 16)} {ret : Addr} {idle flag : Bool} {first n k j : Nat}

theorem waitRetryZeroChecked (h : RunGuardCold.ParkHandler w e sig b u ret idle first n flag k x j a)
    (nr : procWord (roundSlot first n) x.cpu.external 14 = 24) (zero : roundSlot first n = 0) :
    ∃ m, 0 < m ∧ Resume.PlanCost e sig
      (fun t z c o => RunGuardCold.ParkTick w e sig b t z c o ∧
        CodeCheck (fun _ => False) (UserCopy.Bulk.slotStores true (roundSlot first n)) w e sig
          (WithRx (WaitKcP False e sig)) t z c o) m j a
      (RunGuardCold.ParkReturn w e sig b u ret idle flag 24 j a m) := by
  have hw := h.facts.boot.1
  have active : Transport.active a 0 := by
    unfold Transport.active
    rw [h.kept.root]
    exact h.entry.activeZero zero
  have root (v : Fin 16) (act : c6iMetalLayout.activeSlotOfCR3 a.cpu.CR3 = some v) : v = 0 :=
    Option.some.inj (act.symm.trans active)
  have dma : ∀ p v, UserCopy.Bulk.slotStores true (roundSlot first n) p v → ¬ Direct.HighCert.Dma p :=
    fun p v hit => HighCert.slot_away p v hit
  have nic : ∀ p v, UserCopy.Bulk.slotStores true (roundSlot first n) p v → ¬ NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w p :=
    fun _ _ hit => slotNic hw hit
  obtain ⟨m,pos,raw⟩ := waitRetryRaw h nr
  have tk := waitTicksPairedP b (raw.map fun _ _ _ _ _ tick => CodeCheck.dropWait tick)
    h.facts.available root hw dma nic
  have full := Schedule.carry_prior tk.history h.facts.prior
  refine ⟨m,pos,(full.map (Q := fun t z c o => RunGuardCold.ParkTick w e sig b t z c o ∧
    CodeCheck (fun _ => False) (UserCopy.Bulk.slotStores true (roundSlot first n)) w e sig
      (WithRx (WaitKcP False e sig)) t z c o)
    fun _ _ _ _ _ hit => ⟨hit.2.1.tick,hit.1⟩).weaken ?_⟩
  rintro l c ⟨⟨path,lo,⟨_,_,⟨⟨_,res⟩,cs⟩⟩,_⟩,prior⟩
  exact waitParkReturn h (path.map fun _ _ _ _ _ hit => hit.2.1.tick) lo res prior
    (ParkRich.mxcsr (path.map fun _ _ _ _ _ hit => hit.2.1)) (waitOriginAt h res cs)

end Kernel.Proofs.Direct.SlotModel.SysTransition
