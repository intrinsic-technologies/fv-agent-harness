import Kernel.Proofs.ProcessFilePoolWriteRetry
import Kernel.Proofs.ProcessFilePoolReject
import Kernel.Proofs.ProcessOutScheduleInstall
import Kernel.Proofs.ProcessOutScheduleReadPlan
import Kernel.Proofs.ProcessOutScheduleReadRetry
import Kernel.Proofs.ProcessOutScheduleProof
import Kernel.Proofs.ProcessOutsideWait
import Kernel.Proofs.ProcessOutsidePoll
import Kernel.Proofs.ProcessOutReleaseLiveFollow
import Kernel.Proofs.ProcessOutRemoveZero
import Kernel.Proofs.ProcessOutExecCleanupPlan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFilePool
open ProcessOutside.ScheduleProof
open ProcessOutside.Release.Live (ofIntact exitRelease)
open ProcessOutside.Exec (cleanupMeta)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 550000

theorem allRetries : SchedulerOf Surviving atUser := by
  intro w e sig b j i l x t ent landing actual cov before le quiet user
  have put : ProcessOutside.Release.Live.Put :=
    ofIntact ProcessOutside.inodePutIntact ⟨b.cpu.oracle,0⟩
  have law : FrameLaw SlotModel.SysSeek.ReadByte Surviving :=
    @readByteLaw Surviving (@tablePool Surviving tableLaw)
  have loop : SchedulerOf Surviving atUser :=
    scheduler (@scheduleOf _ Surviving atUser)
      (@readFrame _ 0 (@Read.scalarFrames _ Read.scalarPlan)) Writes.scalarRetry
      (@readFrame _ 2 (@Read.vectorFrames _ Read.vectorPlan)) Writes.vectorRetry
      (@frameRetry _ SlotModel.SysSeek.ReadByte Surviving atUser 24 relation law Wait.waitFrames)
      (@frameRetry _ SlotModel.SysSeek.ReadByte Surviving atUser 30 relation law Poll.pollFrames)
      (choice (@choiceLaw _ Surviving atUser) (Rejection.cuts exitRelease put cleanupMeta))
  exact loop ent landing actual cov before le quiet user

theorem afterAnswer (occ : OccupiedAtUser) : AnswerSchedule :=
  answerSchedule occ allRetries

end Kernel.Proofs.Direct.ProcessFilePool
