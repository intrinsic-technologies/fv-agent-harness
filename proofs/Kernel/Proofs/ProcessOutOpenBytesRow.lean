import Kernel.Proofs.ProcessOutOpenBytesTail
import Kernel.Proofs.ProcessOutOpenBytesFront

variable [Kernel.Proofs.NetworkConfig]

set_option maxRecDepth 24000
set_option maxHeartbeats 18000000

copy_replay Kernel.Proofs.OutOpenBytes [
  Kernel.Proofs.Direct.ProcessOutside.ResolvePrefix =>
    Kernel.Proofs.Direct.ProcessOutside.ResolvePrefix,
  Kernel.Proofs.Direct.Resume.PlanCost =>
    Kernel.Proofs.Direct.ProcessOutside.OpenVisit.Bytes.Tracked,
  Kernel.Proofs.Direct.Resume.PlanCost.here =>
    Kernel.Proofs.Direct.ProcessOutside.OpenVisit.Bytes.Tracked.here,
  Kernel.Proofs.Direct.Resume.PlanCost.weaken =>
    Kernel.Proofs.Direct.ProcessOutside.OpenVisit.Bytes.Tracked.weaken,
  Kernel.Proofs.Direct.RunGuardCold.Cost.bindVariable =>
    Kernel.Proofs.Direct.ProcessOutside.OpenVisit.Bytes.Tracked.bindVariable,
  Kernel.Proofs.Direct.ProcessOutside.OpenVisit.Release =>
    Kernel.Proofs.Direct.ProcessOutside.OpenVisit.Bytes.Release,
  Kernel.Proofs.Direct.ProcessOutside.OpenVisit.Journal =>
    Kernel.Proofs.Direct.ProcessOutside.OpenVisit.Bytes.Journal,
  Kernel.Proofs.Direct.ProcessOutside.OpenVisit.area =>
    Kernel.Proofs.Direct.ProcessOutside.OpenVisit.Bytes.area,
  Kernel.Proofs.Direct.ProcessOutside.OpenVisit.widen =>
    Kernel.Proofs.Direct.ProcessOutside.OpenVisit.Bytes.widen,
  Kernel.Proofs.Direct.ProcessOutside.OpenVisit.guardStore =>
    Kernel.Proofs.Direct.ProcessOutside.OpenVisit.Bytes.guardStore,
  Kernel.Proofs.Direct.ProcessOutside.OpenVisit.inc =>
    Kernel.Proofs.Direct.ProcessOutside.OpenVisit.Bytes.inc,
  Kernel.Proofs.Direct.ProcessOutside.OpenVisit.Step =>
    Kernel.Proofs.Direct.ProcessOutside.OpenVisit.Bytes.Step,
  Kernel.Proofs.Direct.ProcessOutside.OpenVisit.relStepP =>
    Kernel.Proofs.Direct.ProcessOutside.OpenVisit.Bytes.relStepP,
  Kernel.Proofs.Direct.ProcessOutside.OpenVisit.relStepRP =>
    Kernel.Proofs.Direct.ProcessOutside.OpenVisit.Bytes.relStepRP,
  Kernel.Proofs.Direct.ProcessOutside.OpenVisit.Guard =>
    Kernel.Proofs.Direct.ProcessOutside.OpenVisit.Bytes.Payload,
  Kernel.Proofs.Direct.ProcessOutside.OpenVisit.Guard.bounds =>
    Kernel.Proofs.Direct.ProcessOutside.OpenVisit.Bytes.Payload.bounds,
  Kernel.Proofs.Direct.ProcessOutside.ClearPrefix =>
    Kernel.Proofs.Direct.ProcessOutside.ClearFrames,
  Kernel.Proofs.Direct.ProcessOutside.OpenVisit.clearPlan =>
    Kernel.Proofs.Direct.ProcessOutside.OpenVisit.Bytes.clearPlan,
  Kernel.Proofs.Direct.ProcessOutside.OpenVisit.publishPlan =>
    Kernel.Proofs.Direct.ProcessOutside.OpenVisit.Bytes.publishPlan,
  Kernel.Proofs.Direct.ProcessOutside.OpenVisit.prepend =>
    Kernel.Proofs.Direct.ProcessOutside.OpenVisit.Bytes.prepend,
  Kernel.Proofs.Direct.ProcessOutside.InodePut =>
    Kernel.Proofs.Direct.ProcessOutside.InodePutIntact,
  Kernel.Proofs.Direct.ProcessOutside.OpenVisit.tailPlan =>
    Kernel.Proofs.Direct.ProcessOutside.OpenVisit.Bytes.tailPlan,
  Kernel.Proofs.Direct.ProcessOutside.OpenVisit.frontPlan =>
    Kernel.Proofs.Direct.ProcessOutside.OpenVisit.Bytes.frontPlan
] in
  Kernel.Proofs.Direct.ProcessOutside.OpenVisit.existingTailPlan
  Kernel.Proofs.Direct.ProcessOutside.OpenVisit.createdTailPlan
  Kernel.Proofs.Direct.ProcessOutside.OpenVisit.bodyPlan
  Kernel.Proofs.Direct.ProcessOutside.OpenVisit.body

namespace Kernel.Proofs.Direct.ProcessOutside.OpenVisit
open SlotModel.FsRun.FamilyFiles (allowedEntry)
set_option autoImplicit false

theorem permitted (resolve : ResolvePrefix) (clear : ClearFrames) (put : InodePutIntact)
    (permission : ParentTest) : Permitted := by
  intro w e sig b j i n ip l h ent call nr arrived cap
  obtain ⟨k,a,pre,src,hist,rd,kc,kp,dk,hm,x,y,fresh,hd,mt⟩ := arrived
  obtain ⟨cost,pos,path⟩ := Kernel.Proofs.OutOpenBytes.Kernel.Proofs.Direct.ProcessOutside.OpenVisit.body
    resolve clear put permission ent.src call nr pre src hist fresh hd mt
    (allowedEntry ent.src src fresh hd mt cap) rd kc hm
  refine ⟨cost,pos,Resume.PlanCost.weaken path ?_⟩
  rintro t c ⟨⟨en,ch,fixed,nb⟩,live⟩
  exact ⟨RunGuardCold.Fresh.finishAtW ent.src call pre src hist rd kp dk fresh hd mt en ch fixed,nb,live⟩

end Kernel.Proofs.Direct.ProcessOutside.OpenVisit
