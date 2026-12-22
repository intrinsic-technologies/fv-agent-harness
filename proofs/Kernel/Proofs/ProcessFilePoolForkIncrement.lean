import Kernel.Proofs.ProcessFilePoolForkSetup

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.PoolFork
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.Direct.ProcessRun
open Direct.UserMap (LayoutWords)
open Direct.LoaderBoundary (Allocated PidBound AvoidCert)
open Direct.FsRecovery (Bounded)
open Kernel.Proofs.OutsideFork.Kernel.Proofs.Direct.SlotModel.ForkTame
local notation "ChildPath" => Kernel.Proofs.Direct.ProcessFilePool.Fork.Cert
local notation "Publication" => Kernel.Proofs.Direct.ProcessOutside.Fork.AtPublish
local notation "pubWeaken" =>
  Kernel.Proofs.OutsideFork.Kernel.Proofs.Direct.SlotModel.ProcessRun.AtPublish.weaken
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 700000
variable {p c : Fin 16} {rs : Regs} {x y : View} {pid : BitVec 32} {n : Nat}
  {Q R : View → Prop}

structure AtIncrement (c : Fin 16) (pid : BitVec 32) (n : Nat) (Q : View → Prop) (x : View) : Prop where
  same : memLoad x.ram 0x20d1f4 32 = pid
  bound : pid.toNat ≤ 0x7ffffffe
  free : memLoad x.ram (fieldAddr c 688) 32 = 0
  store : AvoidCert (fun q => Direct.ProcessOutside.Fork.Protected q ∧ ¬ Window 0x20d1f4 4 q) SlotModel.ForkTame.Stamped 1 x
    (fun y => y.ram = allocatedRam x.ram ∧ y.regs[0] = pid.setWidth 64 ∧
      ChildPath c n y (Publication c pid Q))

theorem AtIncrement.original (h : AtIncrement c pid n Q x) :
    Direct.ProcessOutside.Fork.AtIncrement c pid n Q x :=
  ⟨h.same,h.bound,h.free,h.store.weaken fun _ post => ⟨post.1,post.2.1,post.2.2.original⟩⟩

theorem AtIncrement.weaken (h : AtIncrement c pid n Q x) (f : ∀ y, Q y → R y) :
    AtIncrement c pid n R x :=
  ⟨h.same,h.bound,h.free,h.store.weaken fun _ post =>
    ⟨post.1,post.2.1,post.2.2.weaken fun _ hit => pubWeaken hit f⟩⟩

theorem beforeIncrement (ip : x.pc = 0x2014e1)
    (bound : PidBound x.ram) (guard : ¬pidFull x.ram)
    (free : memLoad x.ram (fieldAddr c 688) 32 = 0)
    (same : memLoad x.ram 0x20d1f4 32 = pid)
    (next : ∀ y, Allocated 0x2014f0 x y → PidBound y.ram → ChildPath c n y (Publication c pid Q)) :
    AvoidCert Direct.ProcessOutside.Fork.Protected SlotModel.ForkTame.Stamped 2 x (AtIncrement c pid n Q) := by
  have high : (memLoad x.ram 0x20d1f4 32).toNat ≤ 0x7ffffffe := Nat.le_of_not_gt guard
  apply AvoidCert.weaken (Kernel.Proofs.OutsideFork.Kernel.Proofs.Direct.SlotModel.LoaderBoundary.loadIncrement ip)
  rintro z ⟨mem,store⟩
  refine ⟨by rw [mem,same],by rw [← same]; exact high,by rw [mem,free],?_⟩
  apply store.weaken
  intro y h
  exact ⟨by rw [mem]; exact h.ram,h.ax.trans (congrArg (BitVec.setWidth 64) same),next y h (h.bound bound high)⟩

theorem successBeforeIncrementStages (pc : x.pc = 0x201497) (sp : x.regs[4] = 0x123fef0)
    (ok : x.regs[0] = 0) (regs : ForkLocals rs p c x.regs) (saved : ForkSaved rs x.ram)
    (pre : InheritSource x.ram p c) (parent : FxState.ValidSlot x.ram p)
    (pidBound : PidBound x.ram) (space : ¬pidFull x.ram) (layout : LayoutWords x.ram)
    (bound : Bounded x.ram p) (small : (cwd x.ram p).toNat < 256) :
    AvoidCert Direct.ProcessOutside.Fork.Protected SlotModel.ForkTame.Stamped 2690 x (AtIncrement c (memLoad x.ram 0x20d1f4 32) (childCost x.ram p) (BackedSuccess rs p c x)) := by
  apply AvoidCert.bind (k := 115) (keepPresent
    (Checked.SlotModel.ProcessRun.fork_fp_copy pre.diff pc sp regs ok))
  rintro y ⟨fp,backFp⟩
  apply AvoidCert.bind (k := 2) (keepPresent
    (Checked.SlotModel.ProcessRun.fork_trap pre.diff fp.pc fp.regs.parent fp.regs.idx))
  rintro z ⟨trap,backTrap⟩
  have same : memLoad z.ram 0x20d1f4 32 = memLoad x.ram 0x20d1f4 32 :=
    trap.pid.trans (fp.counter.load ⟨by decide,by decide,fun _ lo hi => ⟨lo,hi⟩⟩)
  have guard : ¬pidFull z.ram := by unfold pidFull; rw [same]; exact space
  have idx := (trap.keep 12 (by decide) (by decide)).trans fp.regs.idx
  have src := (trap.keep 3 (by decide) (by decide)).trans fp.regs.parent
  have source := pre.frame (fp.roles.trans trap.roles)
  have capped := pidBound.frame (fp.counter.trans trap.counter)
  apply beforeIncrement trap.pc capped guard source.free same
  intro u alloc newBound
  unfold childCost
  apply Kernel.Proofs.Direct.ProcessFilePool.Fork.Cert.bind
    (Kernel.Proofs.Direct.ProcessFilePool.Fork.Cert.keepPresent
      (fieldsAfterIncrement idx src source capped alloc newBound))
  rintro v ⟨fields,backFields⟩
  have child := fp.child (trap.context fields fp.sp fp.regs (fp.saved saved)) parent
  apply (beforePublishStages child pre.diff layout bound small).weaken
  intro _ pub
  apply pubWeaken pub
  rintro _ ⟨root,bp,stages,backRoot⟩
  refine ⟨v,root,bp,stages,fun pr => backRoot (backFields ?_)⟩
  rw [alloc.ram]
  exact (Write.store 0x20d1f4 (memLoad z.ram 0x20d1f4 32 + 1)).present (backTrap (backFp pr))

end Kernel.Proofs.Direct.SlotModel.ProcessRun.PoolFork

set_option maxRecDepth 18000
set_option maxHeartbeats 4000000
copy_replay Kernel.Proofs.FilePoolFork [
  Kernel.Proofs.Direct.ProcessOutside.Fork.AtIncrement =>
    Kernel.Proofs.Direct.SlotModel.ProcessRun.PoolFork.AtIncrement,
  Kernel.Proofs.OutsideFork.Kernel.Proofs.Direct.SlotModel.ProcessRun.AtIncrement.weaken =>
    Kernel.Proofs.Direct.SlotModel.ProcessRun.PoolFork.AtIncrement.weaken,
  Kernel.Proofs.OutsideFork.Kernel.Proofs.Direct.SlotModel.ProcessRun.successBeforeIncrementStages =>
    Kernel.Proofs.Direct.SlotModel.ProcessRun.PoolFork.successBeforeIncrementStages
] in Kernel.Proofs.OutsideFork.Kernel.Proofs.Direct.SlotModel.ProcessRun.Family.toIncrementStages
