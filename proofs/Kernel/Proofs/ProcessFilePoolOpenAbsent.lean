import Kernel.Proofs.ProcessFilePoolOpenPublish
import Kernel.Proofs.ProcessOutOpenAbsent

variable [Kernel.Proofs.NetworkConfig]

set_option maxRecDepth 24000
set_option maxHeartbeats 18000000

copy_replay Kernel.Proofs.FilePoolOpen [
  Kernel.Proofs.Direct.Resume.PlanCost =>
    Kernel.Proofs.Direct.ProcessOutside.OpenVisit.Pool.Tracked,
  Kernel.Proofs.Direct.Resume.PlanCost.here =>
    Kernel.Proofs.Direct.ProcessOutside.OpenVisit.Pool.Tracked.here,
  Kernel.Proofs.Direct.Resume.PlanCost.weaken =>
    Kernel.Proofs.Direct.ProcessOutside.OpenVisit.Pool.Tracked.weaken,
  Kernel.Proofs.Direct.RunGuardCold.Cost.bindVariable =>
    Kernel.Proofs.Direct.ProcessOutside.OpenVisit.Pool.Tracked.bindVariable,
  Kernel.Proofs.Direct.ProcessOutside.OpenVisit.Release =>
    Kernel.Proofs.Direct.ProcessOutside.OpenVisit.Journal,
  Kernel.Proofs.Direct.ProcessOutside.OpenVisit.area =>
    Kernel.Proofs.Direct.ProcessOutside.OpenVisit.Pool.area,
  Kernel.Proofs.Direct.ProcessOutside.OpenVisit.widen =>
    Kernel.Proofs.Direct.ProcessOutside.OpenVisit.Pool.widen,
  Kernel.Proofs.Direct.ProcessOutside.OpenVisit.Step =>
    Kernel.Proofs.Direct.ProcessOutside.OpenVisit.Pool.Step,
  Kernel.Proofs.Direct.ProcessOutside.OpenVisit.relStepP =>
    Kernel.Proofs.Direct.ProcessOutside.OpenVisit.Pool.Replay.relStepP,
  Kernel.Proofs.Direct.ProcessOutside.OpenVisit.relStepRP =>
    Kernel.Proofs.Direct.ProcessOutside.OpenVisit.Pool.Replay.relStepRP,
  Kernel.Proofs.Direct.ProcessOutside.ClearPrefix =>
    Kernel.Proofs.Direct.ProcessOutside.ClearFrames,
  Kernel.Proofs.Direct.ProcessOutside.OpenVisit.clearPlan =>
    Kernel.Proofs.Direct.ProcessOutside.OpenVisit.Pool.clearPlan,
  Kernel.Proofs.Direct.ProcessOutside.OpenVisit.publishPlan =>
    Kernel.Proofs.Direct.ProcessOutside.OpenVisit.Pool.publishPlan,
  Kernel.Proofs.Direct.ProcessOutside.OpenVisit.prepend =>
    Kernel.Proofs.Direct.ProcessOutside.OpenVisit.Pool.Replay.prepend
] in
  Kernel.Proofs.Direct.ProcessOutside.OpenVisit.absentPlan
  Kernel.Proofs.Direct.ProcessOutside.OpenVisit.splitPlan
