import Kernel.Proofs.UserCopyFaultPauses
import Kernel.Proofs.UserCopyFaultReturn

variable [Kernel.Proofs.NetworkConfig]

open Kernel.Proofs.Direct.CopyGuard (OtherStart NoEntry)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1900000

copy_fault_tick Kernel.Proofs.Direct.SysTransition.FromTrap.Context.sysretPhys using (by
  have pc : b.cpu.RIP = 0x207159 := mt.pc.trans v.pc
  unfold OtherStart NoEntry
  rw [pc]
  decide)

copy_fault_tick Kernel.Proofs.Direct.KeyHandoff.iretReturn using (by
  have pc : b.cpu.RIP = 0x2071c6 := mt.pc.trans p.pc
  unfold OtherStart NoEntry
  rw [pc]
  decide)

copy_plain_replay Kernel.Proofs.CopyFault [
  Kernel.Proofs.Direct.RunGuardCold.ScanLog.otherSites => Kernel.Proofs.Direct.CopyGuard.otherSites,
  Kernel.Proofs.Direct.RunGuardCold.ScanLog.Mark => Kernel.Proofs.Direct.CopyGuard.ScanMark,
  Kernel.Proofs.Direct.RunGuardCold.followReturnPhys => Kernel.Proofs.Direct.CopyGuard.followReturnPhys,
  Kernel.Proofs.Direct.SlotModel.FaultDispatch.FaultLoaded.reloadReturn =>
    Kernel.Proofs.CopyChecked.Kernel.Proofs.Direct.SlotModel.FaultDispatch.FaultLoaded.reloadReturn,
  Kernel.Proofs.Registry.PC.ReturnJournal.Checked.SlotModel.Schedule.fault_fresh_return =>
    Kernel.Proofs.CopyChecked.Kernel.Proofs.Registry.PC.ReturnJournal.Checked.SlotModel.Schedule.fault_fresh_return,
  Kernel.Proofs.Registry.PC.ReturnJournal.Checked.SlotModel.Schedule.restart_return =>
    Kernel.Proofs.CopyChecked.Kernel.Proofs.Registry.PC.ReturnJournal.Checked.SlotModel.Schedule.restart_return
] in
  Kernel.Proofs.Direct.SlotModel.FaultDispatch.FaultLoaded.savedNullReturn
  Kernel.Proofs.Direct.RunGuardCold.freshTrapReturnReturn
