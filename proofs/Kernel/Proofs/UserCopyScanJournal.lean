import Kernel.Proofs.ScheduleRunParkInstallJournal
import Kernel.Proofs.UserCopyScanMark
import Kernel.Proofs.UserCopyReplay

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

copy_replay Kernel.Proofs.CopyScan [
  Kernel.Proofs.Direct.RunGuardCold.ScanLog.Mark => Kernel.Proofs.Direct.CopyGuard.ScanMark,
  Kernel.Proofs.Direct.RunGuardCold.ScanLog.stamp => Kernel.Proofs.Direct.CopyGuard.scanStamp,
  Kernel.Proofs.Direct.RunGuardCold.ScanLog.Cert => Kernel.Proofs.Direct.CopyGuard.ScanCert,
  Kernel.Proofs.Direct.RunGuardCold.ParkInstallCert => Kernel.Proofs.Direct.CopyGuard.ParkInstallCert
] in
  Kernel.Proofs.Direct.RunGuardCold.ScanLog.Checked.SlotModel.Schedule.scan_none
  Kernel.Proofs.Direct.RunGuardCold.ScanLog.Checked.SlotModel.Schedule.scan_pop
  Kernel.Proofs.Direct.RunGuardCold.ScanLog.Checked.SlotModel.Schedule.owner_empty
  Kernel.Proofs.Direct.RunGuardCold.ScanLog.Checked.SlotModel.Schedule.IdleChosen.owner_empty
  Kernel.Proofs.Direct.RunGuardCold.ScanLog.Checked.SlotModel.Schedule.try_round
  Kernel.Proofs.Direct.RunGuardCold.ScanLog.Checked.SlotModel.Schedule.try_idle
  Kernel.Proofs.Direct.RunGuardCold.ScanLog.Checked.SlotModel.Schedule.same_root
  Kernel.Proofs.Direct.RunGuardCold.ScanLog.Checked.SlotModel.Schedule.IdleChosen.same_root
  Kernel.Proofs.Direct.RunGuardCold.ScanLog.Checked.SlotModel.Schedule.save_before_load
  Kernel.Proofs.Direct.RunGuardCold.ScanLog.Checked.SlotModel.Schedule.IdleChosen.save_before_load
  Kernel.Proofs.Direct.RunGuardCold.ScanLog.Checked.SlotModel.Schedule.restore_call
  Kernel.Proofs.Direct.RunGuardCold.ScanLog.Checked.SlotModel.Schedule.test_current
  Kernel.Proofs.Direct.RunGuardCold.ScanLog.Checked.SlotModel.Schedule.root_call
  Kernel.Proofs.Direct.RunGuardCold.ScanLog.Checked.SlotModel.Schedule.segments_call
  Kernel.Proofs.Direct.RunGuardCold.ScanLog.Checked.SlotModel.Schedule.zero_ax
  Kernel.Proofs.Direct.RunGuardCold.ScanLog.Checked.SlotModel.Schedule.fs_args
  Kernel.Proofs.Direct.RunGuardCold.ScanLog.Checked.SlotModel.Schedule.gs_args
  Kernel.Proofs.Direct.RunGuardCold.ScanLog.vacant
  Kernel.Proofs.Direct.RunGuardCold.ScanLog.DirectProof.RunGuardCold.parkNoneCert
  Kernel.Proofs.Direct.RunGuardCold.ScanLog.DirectProof.RunGuardCold.parkPopCert
  Kernel.Proofs.Direct.RunGuardCold.parkNarrow
  Kernel.Proofs.Direct.RunGuardCold.parkOwnerCall
  Kernel.Proofs.Direct.RunGuardCold.parkSelfOwner
