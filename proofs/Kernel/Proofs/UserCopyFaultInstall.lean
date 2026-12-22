import Kernel.Proofs.UserCopyFaultPauses
import Kernel.Proofs.UserCopyFaultJournal
import Kernel.Proofs.UserCopyPlainReplay
import Kernel.Proofs.UserCopyParkSwitch
import Kernel.Proofs.UserCopyScanJournal
import Kernel.Proofs.UserFaultLeafLoadInstall

open Kernel.Proofs.Direct.CopyGuard (OtherStart NoEntry)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2300000

copy_fault_tick Kernel.Proofs.Direct.SlotModel.FaultDispatch.fxRestorePhys using (by
  unfold OtherStart NoEntry
  rw [site.pc]
  decide)

copy_fault_tick Kernel.Proofs.Direct.SlotModel.FaultDispatch.fxRetPhys using (by
  unfold OtherStart NoEntry
  rw [pc]
  decide)

copy_fault_tick Kernel.Proofs.Direct.SlotModel.FaultDispatch.nullTrapPhys using (by
  unfold OtherStart NoEntry
  rw [pc]
  cases d <;> decide)

copy_fault_tick Kernel.Proofs.Direct.SlotModel.FaultDispatch.baseTrapPhys using (by
  unfold OtherStart NoEntry
  have site := loc.site
  generalize b.cpu.RIP = ip at site ⊢
  cases site <;> decide)

copy_fault_tick Kernel.Proofs.Direct.SlotModel.FaultDispatch.currentPhys using (by
  unfold OtherStart NoEntry
  rw [pc]
  decide)

namespace Kernel.Proofs.Direct.CopyGuard
open Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Execution

theorem carryPrior {e : PlatformEnv} {sig : SignalSchedule} {k : Nat} {b : PlatformState}
    {P : Check} {n : Nat} {Z : Resume.Post}
    (path : NoPlan e sig P n k b Z) (prior : UserRun.Prior sig k b) :
    NoPlan e sig P n k b (fun j a => Z j a ∧ UserRun.Prior sig j a) :=
  SlotModel.Schedule.carry_prior path prior

end Kernel.Proofs.Direct.CopyGuard

copy_plain_replay Kernel.Proofs.CopyFault [
  Kernel.Proofs.Direct.SlotModel.Schedule.carry_prior => Kernel.Proofs.Direct.CopyGuard.carryPrior,
  Kernel.Proofs.Direct.RunGuardCold.ScanLog.Mark => Kernel.Proofs.Direct.CopyGuard.ScanMark,
  Kernel.Proofs.Direct.RunGuardCold.ScanLog.stamp => Kernel.Proofs.Direct.CopyGuard.scanStamp,
  Kernel.Proofs.Direct.RunGuardCold.ScanLog.Cert => Kernel.Proofs.Direct.CopyGuard.ScanCert,
  Kernel.Proofs.Direct.RunGuardCold.ParkInstallCert => Kernel.Proofs.Direct.CopyGuard.ParkInstallCert,
  Kernel.Proofs.Direct.RunGuardCold.parkNarrow => Kernel.Proofs.CopyScan.Kernel.Proofs.Direct.RunGuardCold.parkNarrow,
  Kernel.Proofs.Direct.RunGuardCold.parkOwnerCall => Kernel.Proofs.CopyScan.Kernel.Proofs.Direct.RunGuardCold.parkOwnerCall,
  Kernel.Proofs.Direct.RunGuardCold.ScanLog.Checked.SlotModel.Schedule.segments_call =>
    Kernel.Proofs.CopyScan.Kernel.Proofs.Direct.RunGuardCold.ScanLog.Checked.SlotModel.Schedule.segments_call,
  Kernel.Proofs.Direct.RunGuardCold.ScanLog.Checked.SlotModel.Schedule.zero_ax =>
    Kernel.Proofs.CopyScan.Kernel.Proofs.Direct.RunGuardCold.ScanLog.Checked.SlotModel.Schedule.zero_ax,
  Kernel.Proofs.Direct.RunGuardCold.ScanLog.Checked.SlotModel.Schedule.fs_args =>
    Kernel.Proofs.CopyScan.Kernel.Proofs.Direct.RunGuardCold.ScanLog.Checked.SlotModel.Schedule.fs_args,
  Kernel.Proofs.Direct.RunGuardCold.ScanLog.Checked.SlotModel.Schedule.gs_args =>
    Kernel.Proofs.CopyScan.Kernel.Proofs.Direct.RunGuardCold.ScanLog.Checked.SlotModel.Schedule.gs_args,
  Kernel.Proofs.Direct.RunGuardCold.parkSwitchTrace => Kernel.Proofs.Direct.CopyGuard.parkSwitchTrace,
  Kernel.Proofs.Direct.RunGuardCold.followInstall => Kernel.Proofs.Direct.CopyGuard.followInstall,
  Kernel.Proofs.Direct.RunGuardCold.followRichPhys => Kernel.Proofs.Direct.CopyGuard.followRichPhys
] in
  Kernel.Proofs.Direct.SlotModel.FaultDispatch.segsPhys
  Kernel.Proofs.Direct.SlotModel.FaultDispatch.restoreReachedPhys
  Kernel.Proofs.Direct.RunGuardCold.WaitingScan.installLocal
