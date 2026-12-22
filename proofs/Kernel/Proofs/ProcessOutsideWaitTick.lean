import Kernel.Proofs.ProcessOutsideWaitKeep
import Kernel.Proofs.ProcessOutScheduleReadPlan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessOutside.ScheduleProof.Wait
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open SlotModel.SysTransition
open SlotModel.SysSeek (ReadByte)
open SlotModel.Schedule (roundSlot)
open RunGuardCold (ParkHandler)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {a b c x : PlatformState} {i : Fin 16} {o : StepObs} {C : Prop} {j k l : Nat}
  {u : Option (Fin 16)} {ret : Addr} {idle flag : Bool} {first n : Nat}

abbrev Raw (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (C : Prop) (i : Fin 16) :=
  CodeCheck (fun _ => False) (SlotModel.UserCopy.Bulk.slotStores true i) w e sig
    (WithRx (Kernel.Proofs.OutsideWait.Kernel.Proofs.Direct.SlotModel.SysTransition.WaitKcS C
      (fun _ => False) (SlotModel.UserCopy.Bulk.slotStores true i) w e sig))

theorem frame (hw : valid w) (hit : Raw w e sig C i k a c o) :
    KeptTick ReadByte k a c o := by
  have sec := hit.1.1.1
  refine ⟨sec.priv.1,?_,Read.pool hw sec⟩
  have avoid : StoresAvoid ReadByte e sig k a := by
    intro p v mem hp
    rcases hit.1.2.1 with tame | ⟨r,free⟩
    · exact tame.1.1.1 p v mem (.inr hp)
    exact free.1.1.1.1 p v mem ⟨.inr hp,notFree hp r⟩
  obtain ⟨_,ret,fr⟩ := RunService.cpu_frame sec.replays avoid
  refine fr.trans (device_frame_on sec.edge ret sec.dma (trap_bar sec) ?_)
  intro p hp
  have := records hp
  unfold FsRun.Records at this
  unfold NicMemory
  rw [nic_addr hw]
  change ¬ ((0x1600000 ≤ p.toNat ∧ p.toNat < 0x1a00000) ∨
    (0xa8000000 ≤ p.toNat ∧ p.toNat < 0xa8002000))
  omega

theorem park (h : ParkHandler w e sig b u ret idle first n flag k x j a)
    (path : Span e sig (Raw w e sig (roundSlot first n ≠ 0) (roundSlot first n)) j a l c) :
    Span e sig (ParkRich w e sig b) j a l c := by
  have hw := h.facts.boot.1
  have dma : ∀ p v, SlotModel.UserCopy.Bulk.slotStores true (roundSlot first n) p v →
      ¬ Direct.HighCert.Dma p := fun p v hit => SlotModel.HighCert.slot_away p v hit
  have nic : ∀ p v, SlotModel.UserCopy.Bulk.slotStores true (roundSlot first n) p v →
      ¬ NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w p := fun _ _ hit => slotNic hw hit
  suffices restricted w c.cpu.external ∧ c.cpu.CR3 = a.cpu.CR3 ∧
      Span e sig (ParkRich w e sig b) j a l c from this.2.2
  refine path.fold (fun r y => restricted w y.cpu.external ∧ y.cpu.CR3 = a.cpu.CR3 ∧
    Span e sig (ParkRich w e sig b) j a r y) ⟨h.facts.available,rfl,.zero _ _⟩ ?_
  rintro r d y o ⟨mem,root,prior⟩ edge hit
  have sec := hit.1.1.1
  have read : ReadsAt e sig r d := by
    by_cases zero : roundSlot first n = 0
    · apply reads_service
      intro v act
      rw [(SlotModel.Kept.raise d (sig r)).root,root] at act
      exact SlotModel.SysTransition.ParkHandler.serviceRoot h zero v act
    rcases hit.1.2.1 with tame | ⟨_,free⟩
    · exact tame.1.2 zero
    exact free.1.1.2 zero
  refine ⟨sec.retain mem,sec.kept.root.trans root,prior.snoc edge
    ⟨⟨⟨sec.priv.1,hit.1.1.2,sec.run,sec.modelReplay mem,.inl sec.live.uart⟩,
      trap_guard_at sec read⟩,?_⟩⟩
  rcases hit.1.2.1 with tame | ⟨v,free⟩
  · exact park_step sec hw (fun p z st hp => tame.1.1.1 p z st (.inl (ParkKeep.phys hp)))
      hit.2 tame.1.1.2 dma nic
  exact freeStep sec hw
    (fun p z st hp => free.1.1.1.1 p z st ⟨.inl (ParkKeep.phys hp.park),freeKeep_away hp v⟩)
    free.1.2.2 hit.2 free.1.1.1.2 dma nic

end Kernel.Proofs.Direct.ProcessOutside.ScheduleProof.Wait
