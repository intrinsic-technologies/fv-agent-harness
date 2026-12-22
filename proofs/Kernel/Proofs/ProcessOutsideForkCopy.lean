import Kernel.Proofs.ProcessOutsideForkBytes
import Kernel.Proofs.UserCopyReplay

namespace Kernel.Proofs.Direct.ProcessOutside.Fork
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.Direct.ProcessRun Kernel.Proofs.KernelObjects.Proc
open SlotModel.ProcessRun (Prepared publishedView allocatedRam)
open Direct.LoaderBoundary (AvoidCert)
set_option autoImplicit false

structure AtPublish (c : Fin 16) (pid : BitVec 32) (Q : View → Prop) (x : View) : Prop where
  pc : x.pc = 0x2015b7
  idx : x.regs[12] = forkOff c.val
  prepared : Prepared x.ram c pid
  afterStore : AvoidCert Protected SlotModel.ForkTame.Stamped 7 (publishedView c x) Q
  result : ∃ t, Q t ∧ t.ram = (publishedView c x).ram

structure AtIncrement (c : Fin 16) (pid : BitVec 32) (n : Nat) (Q : View → Prop) (x : View) : Prop where
  same : memLoad x.ram 0x20d1f4 32 = pid
  bound : pid.toNat ≤ 0x7ffffffe
  free : memLoad x.ram (fieldAddr c 688) 32 = 0
  store : AvoidCert (fun q => Protected q ∧ ¬ Window 0x20d1f4 4 q) SlotModel.ForkTame.Stamped 1 x
    (fun y => y.ram = allocatedRam x.ram ∧ y.regs[0] = pid.setWidth 64 ∧
      AvoidCert (fun q => Protected q ∧ ¬ SlotModel.ForkTame.ChildN c q)
        SlotModel.ForkTame.Stamped n y (AtPublish c pid Q))

end Kernel.Proofs.Direct.ProcessOutside.Fork

set_option maxRecDepth 24000
set_option maxHeartbeats 16000000

copy_replay Kernel.Proofs.OutsideFork [
  Kernel.Proofs.Direct.SlotModel.ForkTame.ForkSet => Kernel.Proofs.Direct.ProcessOutside.Fork.Protected,
  Kernel.Proofs.Direct.SlotModel.HighCert.ForkKT => Kernel.Proofs.Direct.ProcessOutside.Fork.Tracked,
  Kernel.Proofs.Direct.SlotModel.ForkTame.above => Kernel.Proofs.Direct.ProcessOutside.Fork.above,
  Kernel.Proofs.Direct.SlotModel.UserImage.highKept => Kernel.Proofs.Direct.ProcessOutside.Fork.highKept,
  Kernel.Proofs.Direct.SlotModel.UserImage.counterKept => Kernel.Proofs.Direct.ProcessOutside.Fork.counterKept,
  Kernel.Proofs.Direct.SlotModel.UserImage.slotNotKT => Kernel.Proofs.Direct.ProcessOutside.Fork.slotNotKT,
  Kernel.Proofs.Direct.SlotModel.SysTransition.raxTame => Kernel.Proofs.Direct.ProcessOutside.Fork.raxTame,
  Kernel.Proofs.Direct.SlotModel.ProcessRun.lowTame => Kernel.Proofs.Direct.ProcessOutside.Fork.lowTame,
  Kernel.Proofs.Direct.SlotModel.ProcessRun.tfTame => Kernel.Proofs.Direct.ProcessOutside.Fork.tfTame,
  Kernel.Proofs.Direct.SlotModel.ProcessRun.fieldTame => Kernel.Proofs.Direct.ProcessOutside.Fork.fieldTame,
  Kernel.Proofs.Direct.SlotModel.ProcessRun.inodeTame => Kernel.Proofs.Direct.ProcessOutside.Fork.inodeTame,
  Kernel.Proofs.Direct.SlotModel.ProcessRun.AtPublish => Kernel.Proofs.Direct.ProcessOutside.Fork.AtPublish,
  Kernel.Proofs.Direct.SlotModel.ProcessRun.AtPublish.mk => Kernel.Proofs.Direct.ProcessOutside.Fork.AtPublish.mk,
  Kernel.Proofs.Direct.SlotModel.ProcessRun.AtPublish.pc => Kernel.Proofs.Direct.ProcessOutside.Fork.AtPublish.pc,
  Kernel.Proofs.Direct.SlotModel.ProcessRun.AtPublish.idx => Kernel.Proofs.Direct.ProcessOutside.Fork.AtPublish.idx,
  Kernel.Proofs.Direct.SlotModel.ProcessRun.AtPublish.prepared => Kernel.Proofs.Direct.ProcessOutside.Fork.AtPublish.prepared,
  Kernel.Proofs.Direct.SlotModel.ProcessRun.AtPublish.afterStore => Kernel.Proofs.Direct.ProcessOutside.Fork.AtPublish.afterStore,
  Kernel.Proofs.Direct.SlotModel.ProcessRun.AtPublish.result => Kernel.Proofs.Direct.ProcessOutside.Fork.AtPublish.result,
  Kernel.Proofs.Direct.SlotModel.ProcessRun.AtIncrement => Kernel.Proofs.Direct.ProcessOutside.Fork.AtIncrement,
  Kernel.Proofs.Direct.SlotModel.ProcessRun.AtIncrement.mk => Kernel.Proofs.Direct.ProcessOutside.Fork.AtIncrement.mk,
  Kernel.Proofs.Direct.SlotModel.ProcessRun.AtIncrement.same => Kernel.Proofs.Direct.ProcessOutside.Fork.AtIncrement.same,
  Kernel.Proofs.Direct.SlotModel.ProcessRun.AtIncrement.bound => Kernel.Proofs.Direct.ProcessOutside.Fork.AtIncrement.bound,
  Kernel.Proofs.Direct.SlotModel.ProcessRun.AtIncrement.free => Kernel.Proofs.Direct.ProcessOutside.Fork.AtIncrement.free,
  Kernel.Proofs.Direct.SlotModel.ProcessRun.AtIncrement.store => Kernel.Proofs.Direct.ProcessOutside.Fork.AtIncrement.store
] in
  Kernel.Proofs.Direct.SlotModel.ProcessRun.Family.forkRejectTame
  Kernel.Proofs.Direct.SlotModel.ProcessRun.Family.toIncrementStages
  Kernel.Proofs.Direct.SlotModel.ProcessRun.Family.afterPublishWith
  Kernel.Proofs.Direct.SlotModel.ProcessRun.AtPublish.store
  Kernel.Proofs.Direct.SlotModel.ProcessRun.AtPublish.weaken
