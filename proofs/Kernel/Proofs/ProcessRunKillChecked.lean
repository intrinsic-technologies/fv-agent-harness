import Kernel.Proofs.ProcessRunDriverReplay
import Kernel.Proofs.ProcessRunKillVictimCall
import Kernel.Proofs.ProcessRunKillScanStrong
import Kernel.Proofs.ProcessRunKillVictimTicks
import Kernel.Proofs.AssemblyDriverCheckedAvoid
import Kernel.Proofs.AssemblyDriverCheckedEntry
import Kernel.Proofs.AssemblyDriverCheckedOrigin
import Kernel.Proofs.AssemblyDriverCheckedPlan
import Kernel.Proofs.AssemblyDriverCheckedRule
import Kernel.Proofs.AssemblyDriverCheckedStub
import Kernel.Proofs.AssemblyPark
import Kernel.Proofs.ColdGuardRngMeta
import Kernel.Proofs.FsRunReadAdvance
import Kernel.Proofs.HighCopySilentAdminPath
import Kernel.Proofs.HighCopyStackSuccess
import Kernel.Proofs.PrepCertPairState
import Kernel.Proofs.PrepPciCycleRun
import Kernel.Proofs.PrepPciScan
import Kernel.Proofs.RunGuardAnswerPick
import Kernel.Proofs.AssemblySliceLayoutCursors
import Kernel.Proofs.ScheduleRunRetryPlan
import Kernel.Proofs.RunGuardRecurringSelf

variable [Kernel.Proofs.NetworkConfig]

slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.SysTransition.History Kernel.Proofs.Direct.SlotModel.ProcessKill.Checked Safe.tail_call
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.SysTransition.History Kernel.Proofs.Direct.SlotModel.ProcessKill.Checked Safe.check_runnable
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.SysTransition.History Kernel.Proofs.Direct.SlotModel.ProcessKill.Checked Safe.check_block
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.SysTransition.History Kernel.Proofs.Direct.SlotModel.ProcessKill.Checked Safe.unwind
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.SysTransition.History Kernel.Proofs.Direct.SlotModel.ProcessKill.Checked Safe.result_store
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.SysTransition.History Kernel.Proofs.Direct.SlotModel.ProcessKill.Checked Safe.routeKill
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.SysTransition.History Kernel.Proofs.Direct.SlotModel.ProcessKill.Checked Safe.tail2084f2
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.SysTransition.History Kernel.Proofs.Direct.SlotModel.ProcessKill.Checked Safe.Reply.nonblocking
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.ProcessKill Kernel.Proofs.Direct.SlotModel.ProcessKill.Checked kill_route
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.ProcessKill Kernel.Proofs.Direct.SlotModel.ProcessKill.Checked kill_badpid
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.ProcessKill Kernel.Proofs.Direct.SlotModel.ProcessKill.Checked kill_pid9
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.ProcessKill Kernel.Proofs.Direct.SlotModel.ProcessKill.Checked kill_pid0
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.ProcessKill Kernel.Proofs.Direct.SlotModel.ProcessKill.Checked kill_exit
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.ProcessKill Kernel.Proofs.Direct.SlotModel.ProcessKill.Checked KillRoute.refused
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.ProcessKill Kernel.Proofs.Direct.SlotModel.ProcessKill.Checked KillRoute.schedule
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.ProcessKill Kernel.Proofs.Direct.SlotModel.ProcessKill.Checked kill_answer_signal
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.ProcessKill Kernel.Proofs.Direct.SlotModel.ProcessKill.Checked kill_answer_pid9
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.ProcessKill Kernel.Proofs.Direct.SlotModel.ProcessKill.Checked kill_answer_pid0
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.ProcessKill Kernel.Proofs.Direct.SlotModel.ProcessKill.Checked kill_answer
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.ProcessKill Kernel.Proofs.Direct.SlotModel.ProcessKill.Checked stateTest
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.ProcessKill Kernel.Proofs.Direct.SlotModel.ProcessKill.Checked pidTest
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.ProcessKill Kernel.Proofs.Direct.SlotModel.ProcessKill.Checked scanAdvance
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.ProcessKill Kernel.Proofs.Direct.SlotModel.ProcessKill.Checked parentTest
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.ProcessKill Kernel.Proofs.Direct.SlotModel.ProcessKill.Checked signalTest
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.ProcessKill Kernel.Proofs.Direct.SlotModel.ProcessKill.Checked zombieTest
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.ProcessKill Kernel.Proofs.Direct.SlotModel.ProcessKill.Checked scanAnswer
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.ProcessKill Kernel.Proofs.Direct.SlotModel.ProcessKill.Checked scanEperm
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.ProcessKill Kernel.Proofs.Direct.SlotModel.ProcessKill.Checked victimCall
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.ProcessKill Kernel.Proofs.Direct.SlotModel.ProcessKill.Checked skipFree
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.ProcessKill Kernel.Proofs.Direct.SlotModel.ProcessKill.Checked skipMiss
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.ProcessKill Kernel.Proofs.Direct.SlotModel.ProcessKill.Checked hitStep
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.ProcessKill Kernel.Proofs.Direct.SlotModel.ProcessKill.Checked lastJump
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.ProcessKill Kernel.Proofs.Direct.SlotModel.ProcessKill.Checked slotStep
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.ProcessKill Kernel.Proofs.Direct.SlotModel.ProcessKill.Checked loop
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.ProcessKill Kernel.Proofs.Direct.SlotModel.ProcessKill.Checked scan
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.ProcessKill Kernel.Proofs.Direct.SlotModel.ProcessKill.Checked kill_goodpid
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.ProcessKill Kernel.Proofs.Direct.SlotModel.ProcessKill.Checked kill_start9
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.ProcessKill Kernel.Proofs.Direct.SlotModel.ProcessKill.Checked kill_start0
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.ProcessKill Kernel.Proofs.Direct.SlotModel.ProcessKill.Checked hit_parent
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.ProcessKill Kernel.Proofs.Direct.SlotModel.ProcessKill.Checked hitEperm
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.ProcessKill Kernel.Proofs.Direct.SlotModel.ProcessKill.Checked hit_signal
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.ProcessKill Kernel.Proofs.Direct.SlotModel.ProcessKill.Checked hitZero
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.ProcessKill Kernel.Proofs.Direct.SlotModel.ProcessKill.Checked hit_zombie
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.ProcessKill Kernel.Proofs.Direct.SlotModel.ProcessKill.Checked hitZombie
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.ProcessKill Kernel.Proofs.Direct.SlotModel.ProcessKill.Checked hitVictim
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.ProcessKill Kernel.Proofs.Direct.SlotModel.ProcessKill.Checked afterScan
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.ProcessKill Kernel.Proofs.Direct.SlotModel.ProcessKill.Checked scanFrom
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.ProcessKill Kernel.Proofs.Direct.SlotModel.ProcessKill.Checked KillRoute.refusedBy
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.ProcessKill Kernel.Proofs.Direct.SlotModel.ProcessKill.Checked KillRoute.scheduleAny
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.ProcessKill Kernel.Proofs.Direct.SlotModel.ProcessKill.Checked kill_answer_scanWith
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.ProcessKill Kernel.Proofs.Direct.SlotModel.ProcessKill.Checked kill_answer_scan9
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.ProcessKill Kernel.Proofs.Direct.SlotModel.ProcessKill.Checked kill_answer_scan0
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.ProcessKill Kernel.Proofs.Direct.SlotModel.ProcessKill.Checked kill_answer_scan
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.ProcessKill Kernel.Proofs.Direct.SlotModel.ProcessKill.Checked scanVictimFrom
