import Kernel.Proofs.UserCopyNoPlan
import Kernel.Proofs.UserCopyScanLoad
import Kernel.Proofs.UserCopyParkSwitch

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.CopyReplay
open Lean Elab Command
open Kernel.Proofs.Direct
set_option autoImplicit false

def scanRules : NameMap Name :=
  let rules : List (Name × Name) :=
    [(``RunGuardCold.ScanLog.Mark, ``CopyGuard.ScanMark),
     (``RunGuardCold.ScanLog.stamp, ``CopyGuard.scanStamp),
     (``RunGuardCold.ScanLog.Cert, ``CopyGuard.ScanCert),
     (``RunGuardCold.ParkInstallCert, ``CopyGuard.ParkInstallCert),
     (``RunGuardCold.ScanLog.followTrap, ``CopyGuard.followTrap),
     (``RunGuardCold.ScanLog.followKernel, ``CopyGuard.followKernel),
     (``RunGuardCold.parkSwitchTrace, ``CopyGuard.parkSwitchTrace),
     (``RunGuardCold.WaitingScan.loadTrace, ``CopyGuard.loadTrace)]
  rules.foldl (fun table rule => table.insert rule.1 rule.2) noPlanRules

elab "copy_scan_replay " dst:ident " [" rules:copyReplayRule,* "] " "in " roots:ident+ : command => do
  let mut table := scanRules
  for r in rules.getElems do
    table := table.insert r.raw[0].getId r.raw[2].getId
  liftCoreM (run ⟨dst.getId, table⟩ (roots.map (·.getId)))

end Kernel.Proofs.CopyReplay

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

copy_scan_replay Kernel.Proofs.CopyScan [] in
  Kernel.Proofs.Direct.RunGuardCold.ParkFacts.retryTrace
  Kernel.Proofs.Direct.RunGuardCold.ParkFacts.pollTrace
  Kernel.Proofs.Direct.RunGuardCold.WaitingState.passAnswerTrace
  Kernel.Proofs.Direct.RunGuardCold.ParkFacts.firstTrace
  Kernel.Proofs.Direct.RunGuardCold.ParkFacts.popTrace
  Kernel.Proofs.Direct.RunGuardCold.ParkFacts.recheckTrace
  Kernel.Proofs.Direct.RunGuardCold.ParkFacts.rescanTrace
  Kernel.Proofs.Direct.RunGuardCold.ParkHandler.restoreTrace
