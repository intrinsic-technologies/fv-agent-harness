import Kernel.Proofs.ProcessRunKillChecked
import Kernel.Proofs.AssemblyDriverFramedNetwork
import Kernel.Proofs.AssemblyDriverFramedOrigin
import Kernel.Proofs.AssemblyDriverFramedPlan
import Kernel.Proofs.AssemblyDriverFramedPrefix
import Kernel.Proofs.AssemblyDriverFramedRule

variable [Kernel.Proofs.NetworkConfig]

slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.ProcessKill.Checked Kernel.Proofs.Direct.SlotModel.ProcessKill.Framed Safe.tail_call
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.ProcessKill.Checked Kernel.Proofs.Direct.SlotModel.ProcessKill.Framed Safe.check_runnable
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.ProcessKill.Checked Kernel.Proofs.Direct.SlotModel.ProcessKill.Framed Safe.check_block
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.ProcessKill.Checked Kernel.Proofs.Direct.SlotModel.ProcessKill.Framed Safe.unwind
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.ProcessKill.Checked Kernel.Proofs.Direct.SlotModel.ProcessKill.Framed Safe.result_store
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.ProcessKill.Checked Kernel.Proofs.Direct.SlotModel.ProcessKill.Framed Safe.routeKill
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.ProcessKill.Checked Kernel.Proofs.Direct.SlotModel.ProcessKill.Framed Safe.tail2084f2
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.ProcessKill.Checked Kernel.Proofs.Direct.SlotModel.ProcessKill.Framed Safe.Reply.nonblocking
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.ProcessKill.Checked Kernel.Proofs.Direct.SlotModel.ProcessKill.Framed kill_enter
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.ProcessKill.Checked Kernel.Proofs.Direct.SlotModel.ProcessKill.Framed kill_signal
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.ProcessKill.Checked Kernel.Proofs.Direct.SlotModel.ProcessKill.Framed kill_route
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.ProcessKill.Checked Kernel.Proofs.Direct.SlotModel.ProcessKill.Framed kill_badpid
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.ProcessKill.Checked Kernel.Proofs.Direct.SlotModel.ProcessKill.Framed kill_pid9
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.ProcessKill.Checked Kernel.Proofs.Direct.SlotModel.ProcessKill.Framed kill_pid0
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.ProcessKill.Checked Kernel.Proofs.Direct.SlotModel.ProcessKill.Framed kill_exit
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.ProcessKill.Checked Kernel.Proofs.Direct.SlotModel.ProcessKill.Framed KillRoute.refused
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.ProcessKill.Checked Kernel.Proofs.Direct.SlotModel.ProcessKill.Framed KillRoute.schedule
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.ProcessKill.Checked Kernel.Proofs.Direct.SlotModel.ProcessKill.Framed kill_answer_signal
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.ProcessKill.Checked Kernel.Proofs.Direct.SlotModel.ProcessKill.Framed kill_answer_pid9
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.ProcessKill.Checked Kernel.Proofs.Direct.SlotModel.ProcessKill.Framed kill_answer_pid0
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.ProcessKill.Checked Kernel.Proofs.Direct.SlotModel.ProcessKill.Framed kill_answer
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.ProcessKill.Checked Kernel.Proofs.Direct.SlotModel.ProcessKill.Framed stateTest
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.ProcessKill.Checked Kernel.Proofs.Direct.SlotModel.ProcessKill.Framed pidTest
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.ProcessKill.Checked Kernel.Proofs.Direct.SlotModel.ProcessKill.Framed scanAdvance
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.ProcessKill.Checked Kernel.Proofs.Direct.SlotModel.ProcessKill.Framed parentTest
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.ProcessKill.Checked Kernel.Proofs.Direct.SlotModel.ProcessKill.Framed signalTest
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.ProcessKill.Checked Kernel.Proofs.Direct.SlotModel.ProcessKill.Framed zombieTest
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.ProcessKill.Checked Kernel.Proofs.Direct.SlotModel.ProcessKill.Framed scanAnswer
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.ProcessKill.Checked Kernel.Proofs.Direct.SlotModel.ProcessKill.Framed scanEperm
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.ProcessKill.Checked Kernel.Proofs.Direct.SlotModel.ProcessKill.Framed victimCall
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.ProcessKill.Checked Kernel.Proofs.Direct.SlotModel.ProcessKill.Framed skipFree
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.ProcessKill.Checked Kernel.Proofs.Direct.SlotModel.ProcessKill.Framed skipMiss
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.ProcessKill.Checked Kernel.Proofs.Direct.SlotModel.ProcessKill.Framed hitStep
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.ProcessKill.Checked Kernel.Proofs.Direct.SlotModel.ProcessKill.Framed lastJump
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.ProcessKill.Checked Kernel.Proofs.Direct.SlotModel.ProcessKill.Framed slotStep
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.ProcessKill.Checked Kernel.Proofs.Direct.SlotModel.ProcessKill.Framed loop
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.ProcessKill.Checked Kernel.Proofs.Direct.SlotModel.ProcessKill.Framed scan
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.ProcessKill.Checked Kernel.Proofs.Direct.SlotModel.ProcessKill.Framed kill_goodpid
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.ProcessKill.Checked Kernel.Proofs.Direct.SlotModel.ProcessKill.Framed kill_start9
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.ProcessKill.Checked Kernel.Proofs.Direct.SlotModel.ProcessKill.Framed kill_start0
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.ProcessKill.Checked Kernel.Proofs.Direct.SlotModel.ProcessKill.Framed hit_parent
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.ProcessKill.Checked Kernel.Proofs.Direct.SlotModel.ProcessKill.Framed hitEperm
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.ProcessKill.Checked Kernel.Proofs.Direct.SlotModel.ProcessKill.Framed hit_signal
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.ProcessKill.Checked Kernel.Proofs.Direct.SlotModel.ProcessKill.Framed hitZero
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.ProcessKill.Checked Kernel.Proofs.Direct.SlotModel.ProcessKill.Framed hit_zombie
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.ProcessKill.Checked Kernel.Proofs.Direct.SlotModel.ProcessKill.Framed hitZombie
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.ProcessKill.Checked Kernel.Proofs.Direct.SlotModel.ProcessKill.Framed hitVictim
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.ProcessKill.Checked Kernel.Proofs.Direct.SlotModel.ProcessKill.Framed afterScan
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.ProcessKill.Checked Kernel.Proofs.Direct.SlotModel.ProcessKill.Framed scanFrom
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.ProcessKill.Checked Kernel.Proofs.Direct.SlotModel.ProcessKill.Framed KillRoute.refusedBy
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.ProcessKill.Checked Kernel.Proofs.Direct.SlotModel.ProcessKill.Framed KillRoute.scheduleAny
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.ProcessKill.Checked Kernel.Proofs.Direct.SlotModel.ProcessKill.Framed kill_answer_scanWith
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.ProcessKill.Checked Kernel.Proofs.Direct.SlotModel.ProcessKill.Framed kill_answer_scan9
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.ProcessKill.Checked Kernel.Proofs.Direct.SlotModel.ProcessKill.Framed kill_answer_scan0
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.ProcessKill.Checked Kernel.Proofs.Direct.SlotModel.ProcessKill.Framed kill_answer_scan
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.ProcessKill.Checked Kernel.Proofs.Direct.SlotModel.ProcessKill.Framed scanVictimFrom
