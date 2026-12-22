import Kernel.Proofs.ProcessFilePoolOpenGuard

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessOutside.OpenVisit.Pool.Replay
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open RunGuardCold.Fresh (SegEnd)
open NetRun.DenialVisit (LeafCert)
set_option autoImplicit false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a : PlatformState} {k n : Nat} {x : View} {Q : View → Prop} {S : Resume.Post}

theorem relStepRP (handler : SlotModel.KernelHandler w e sig) (rd : SlotModel.Ready w e a)
    (kc : SlotModel.KernelState a) (hm : restricted w a.cpu.external) (mt : Matches x (view a))
    (cert : LeafCert Journal n x Q)
    (next : ∀ l c y, SegEnd w e sig b k a l c → restricted w c.cpu.external → Q y →
      Matches y (view c) → ∃ m, Tracked e sig Step m l c S) :
    ∃ m, Tracked e sig Step m k a S :=
  Pool.relStepRP handler rd kc hm mt cert next

theorem relStepP (handler : SlotModel.KernelHandler w e sig) (rd : SlotModel.Ready w e a)
    (kc : SlotModel.KernelState a) (mt : Matches x (view a))
    (cert : LeafCert Journal n x Q)
    (next : ∀ l c y, SegEnd w e sig b k a l c → Q y → Matches y (view c) →
      ∃ m, Tracked e sig Step m l c S) :
    ∃ m, Tracked e sig Step m k a S :=
  Pool.relStepP handler rd kc mt cert next

theorem prepend {l : Nat} {c : PlatformState} {R : Resume.Post} (seg : SegEnd w e sig b k a l c)
    (h : ∃ cost, Tracked e sig Step cost l c (fun l' c' =>
      SegEnd w e sig b l c l' c' ∧ R l' c')) :
    ∃ cost, Tracked e sig Step cost l c (fun l' c' =>
      SegEnd w e sig b k a l' c' ∧ R l' c') :=
  Pool.prepend seg h

end Kernel.Proofs.Direct.ProcessOutside.OpenVisit.Pool.Replay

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
    Kernel.Proofs.Direct.ProcessOutside.OpenVisit.Pool.Replay.relStepRP
] in
  Kernel.Proofs.OutOpenReplay.Kernel.Proofs.Direct.SlotModel.FsRun.SysOpen.headA
  Kernel.Proofs.OutOpenReplay.Kernel.Proofs.Direct.SlotModel.FsRun.SysOpen.splitExit
  Kernel.Proofs.OutOpenReplay.Kernel.Proofs.Direct.SlotModel.FsRun.SysOpen.existsPlanP
  Kernel.Proofs.OutOpenReplay.Kernel.Proofs.Direct.SlotModel.FsRun.SysOpen.scanPlanP
  Kernel.Proofs.OutOpenReplay.Kernel.Proofs.Direct.SlotModel.FsRun.SysOpen.enospcPlanP
  Kernel.Proofs.OutOpenReplay.Kernel.Proofs.Direct.SlotModel.FsRun.SysOpen.afterAllocPlanP
