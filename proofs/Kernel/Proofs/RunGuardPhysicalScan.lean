import Kernel.Proofs.RunGuardPhysicalJournalRule
import Kernel.Proofs.ScheduleRunParkChoice
import Kernel.Proofs.AssemblyStrongDispatch
import Kernel.Proofs.ScheduleRunParkIdle
import Kernel.Proofs.ScheduleRunWaitingChoice

namespace Kernel.Proofs.Direct.RunGuardCold.ScanLog
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open SlotModel.Schedule (Tried roundSlot skipWord ScanReturn IdlePoll IdleOutside roundCost scanFirst stateWord)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

scan_journal Kernel.Proofs.Registry.PC.Journal.Checked.SlotModel.Schedule.try_idle
scan_journal Kernel.Proofs.Registry.PC.Journal.Checked.SlotModel.Schedule.scan_none
scan_journal Kernel.Proofs.Direct.SlotModel.FaultDispatch.idleRepeatCert

scan_journal Kernel.Proofs.Registry.PC.Journal.Checked.SlotModel.Schedule.try_round
scan_journal Kernel.Proofs.Direct.RunGuardCold.parkNoneCert
scan_journal Kernel.Proofs.Direct.RunGuardCold.parkPopCert
scan_journal Kernel.Proofs.Registry.PC.Journal.Checked.SlotModel.Schedule.owner_empty
scan_journal Kernel.Proofs.Registry.PC.Journal.Checked.SlotModel.Schedule.IdleChosen.owner_empty

theorem scanExit {x : View} {ret : Addr} (tried : Tried true 0 0 ret x)
    (emptySlots : ∀ v, skipWord x.ram v) :
    Cert 10 x (fun y => ScanReturn true ret 0xffffffff y ∧ y.ram = x.ram) := by
  obtain ⟨d,_,_,halt⟩ := tried.stop
  rcases halt.stop with ⟨_,pc⟩ | ⟨_,⟨blocked,_⟩ | ⟨run,_⟩⟩
  · exact Checked.SlotModel.Schedule.scan_none pc halt.sp halt.stack
  · exact ((emptySlots (roundSlot 0 d)).1 blocked).elim
  · exact ((emptySlots (roundSlot 0 d)).2 run).elim

theorem vacant {x : View} {ret : Addr} (poll : IdlePoll ret x)
    (seed : scanFirst x.ram = 0) (all : ∀ v, skipWord x.ram v) :
    Cert (16 + roundCost 0 x.ram 16 0 + (10 + 4)) x
      (fun y => IdlePoll ret y ∧ Frame IdleOutside x.ram y.ram) := by
  refine Cert.bind (m := 10 + 4) (Checked.SlotModel.Schedule.try_idle poll seed) ?_
  rintro y ⟨tried,fr⟩
  have skipped : ∀ v, skipWord y.ram v := by
    intro v
    unfold skipWord
    rw [stateWord.idle fr v]
    exact all v
  refine Cert.bind (m := 4) (scanExit tried skipped) ?_
  rintro z ⟨out,same⟩
  apply Cert.weaken (DirectProof.SlotModel.FaultDispatch.idleRepeatCert out)
  rintro a ⟨again,tail⟩
  rw [same] at tail
  exact ⟨again,fr.trans (tail.mono fun _ hp => SlotModel.FaultDispatch.idle_scan hp)⟩

end Kernel.Proofs.Direct.RunGuardCold.ScanLog
