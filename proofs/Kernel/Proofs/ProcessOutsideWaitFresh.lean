import Kernel.Proofs.ProcessOutsideWaitTick
import Kernel.Proofs.VisitWaitFreshBody

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessOutside.ScheduleProof.Wait
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open SlotModel.SysTransition
open RunGuardCold.Fresh.VisitWait (AtHandler BodyPost)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {a b c : PlatformState} {i : Fin 16} {j l : Nat}

theorem freshPlan (p : AtHandler w e sig b j i a) :
    ∃ m, 0 < m ∧ Resume.PlanCost e sig (Raw w e sig (i ≠ 0) i) m j a (BodyPost w e i a) := by
  have safe := SlotModel.UserCopy.Bulk.slotStores.protects p.world true i
  have stack : Direct.FamilyWait4.Stack 0x123ff18 := .inl rfl
  obtain ⟨m,code⟩ := Kernel.Proofs.OutsideWait.Kernel.Proofs.Direct.SlotModel.SysTransition.waitBodyS
    (e := e) (sig := sig) (C := i ≠ 0) p.world safe stack p.pc p.sp p.caller p.low p.proc
    p.layout p.tree p.backed p.present (fun _ _ _ log => ⟨rfl,by
      obtain ⟨_,_,mapped,_⟩ := log
      exact Kernel.Spec.PageTable.userByteAddress_in_slot mapped⟩) id
  exact ⟨m,p.follow code
    Kernel.Proofs.OutsideWait.Kernel.Proofs.Direct.SlotModel.SysTransition.WaitKcS.pause⟩

theorem freshPaired (base : PlatformState) (hw : valid w)
    (hm : restricted w a.cpu.external) (rootAt : c6iMetalLayout.activeSlotOfCR3 a.cpu.CR3 = some i)
    (path : Span e sig (Raw w e sig (i ≠ 0) i) j a l c) :
    Span e sig (ParkPaired w e sig base) j a l c := by
  suffices restricted w c.cpu.external ∧ c.cpu.CR3 = a.cpu.CR3 ∧
      Span e sig (ParkPaired w e sig base) j a l c from this.2.2
  refine path.fold (fun r y => restricted w y.cpu.external ∧ y.cpu.CR3 = a.cpu.CR3 ∧
    Span e sig (ParkPaired w e sig base) j a r y) ⟨hm,rfl,.zero _ _⟩ ?_
  rintro r d y o ⟨mem,root,prior⟩ edge hit
  have sec := hit.1.1.1
  have read : ReadsAt e sig r d := by
    by_cases zero : i = 0
    · apply reads_service
      intro v act
      rw [(SlotModel.Kept.raise d (sig r)).root,root,rootAt] at act
      exact (Option.some.inj act).symm.trans zero
    rcases hit.1.2.1 with tame | ⟨_,free⟩
    · exact tame.1.2 zero
    exact free.1.1.2 zero
  refine ⟨sec.retain mem,sec.kept.root.trans root,prior.snoc edge
    ⟨⟨⟨⟨sec.priv.1,hit.1.1.2,sec.run,sec.modelReplay mem,.inl sec.live.uart⟩,
      trap_guard_at sec read⟩,?_⟩,CodeCheck.paired hit⟩⟩
  rcases hit.1.2.1 with tame | ⟨v,free⟩
  · exact park_step sec hw (fun p z st hp => tame.1.1.1 p z st (.inl (ParkKeep.phys hp)))
      hit.2 tame.1.1.2 slotStores_dma (slotStores_nic hw)
  exact freeStep sec hw
    (fun p z st hp => free.1.1.1.1 p z st ⟨.inl (ParkKeep.phys hp.park),freeKeep_away hp v⟩)
    free.1.2.2 hit.2 free.1.1.1.2 slotStores_dma (slotStores_nic hw)

end Kernel.Proofs.Direct.ProcessOutside.ScheduleProof.Wait
