import Kernel.Proofs.ProcessOutScheduleInstall
import Kernel.Proofs.ProcessOutScheduleReadPlan
import Kernel.Proofs.ProcessOutScheduleReadRetry
import Kernel.Proofs.ProcessOutScheduleWrite
import Kernel.Proofs.ProcessOutsideWaitSpec

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessOutside
open X86.Machine
open RunGuardCold (ParkHandler)
open SlotModel.Schedule (roundSlot)
open ScheduleProof
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

def ParkTargets : Prop :=
  ∀ {w e sig b u ret idle first n flag k x j a},
    ParkHandler w e sig b u ret idle first n flag k x j a →
      WriteTargets a.cpu.external (roundSlot first n)

theorem scheduleWith (writes : WritePlan) (vectors : VectorPlan) (targets : ParkTargets)
    (wait : WaitFrames) (poll : PollFrames) (reject : RejectCuts) : Scheduler := by
  intro w e sig b j i l x t entry start actual cov lo le away
  have law : FrameLaw SlotModel.SysSeek.ReadByte Between :=
    @readByteLaw Between (@tablePool Between betweenTable)
  let allCuts : Target := fun _ _ => True
  exact scheduleRows (@readRetry _ 0 (@Read.scalarFrames _ Read.scalarPlan)) (@scalarRetry _ targets writes)
    (@readRetry _ 2 (@Read.vectorFrames _ Read.vectorPlan)) (@vectorRetry _ targets vectors)
    (@retryBetween _ 24 (@frameRetry _ SlotModel.SysSeek.ReadByte Between allCuts 24 betweenRelation law wait))
    (@retryBetween _ 30 (@frameRetry _ SlotModel.SysSeek.ReadByte Between allCuts 30 betweenRelation law poll))
    (@choiceCut _ reject) entry start actual cov lo le away

end Kernel.Proofs.Direct.ProcessOutside
