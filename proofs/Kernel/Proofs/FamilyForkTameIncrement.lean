import Kernel.Proofs.FamilyForkTameSetup

namespace Kernel.Proofs.Direct.SlotModel.LoaderBoundary
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
open scoped Kernel.Proofs.Direct.Schedule.SlotMem LeafMem
open Direct.LoaderBoundary (Allocated PidBound inc32 counter AvoidCert Avoids)
open Kernel.Proofs.Registry.PC.Mx (unchanged)
open Kernel.Proofs.Direct.SlotModel.ForkTame (mark)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

abbrev StoreCert := AvoidCert ForkTame.PAlloc
  Kernel.Proofs.Direct.SlotModel.ForkTame.Stamped 1

theorem loadIncrement {x : View} (ip : x.pc = 0x2014e1) :
    ForkTame.TCert 2 x (fun y => y.ram = x.ram ∧ StoreCert y (Allocated 0x2014f0 x)) := by
  apply AvoidCert.atPc ip
  refine .issue (mark _ _ ip2014e1 rfl unchanged) rfl counter (fun _ => .nil) fun _ => ?_
  refine .issue (mark _ _ ip2014e7 rfl unchanged) rfl trivial (fun _ => .nil) fun _ => ?_
  refine .done ⟨rfl,.issue (mark _ _ ip2014ea rfl unchanged)
    rfl nextPid (fun _ => ?_) fun _ => .done ?_⟩
  · direct_regs [Form.load32,Direct.PrepMap.lea32,leaSpec,Form.store32,inc32]
    exact ForkTame.pidStore _
  direct_regs [Form.load32,Direct.PrepMap.lea32,leaSpec,Form.store32,inc32]
  refine ⟨rfl,by simp,by simp; exact congrArg (BitVec.setWidth 64) (inc32 _),?_,rfl,
    congrArg (memStore x.ram 0x20d1f4) (inc32 (memLoad x.ram 0x20d1f4 32))⟩
  intro j hj h0 h1
  simp [Ne.symm h0,Ne.symm h1]

end Kernel.Proofs.Direct.SlotModel.LoaderBoundary

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.Direct.ProcessRun
open Direct.UserMap (LayoutWords)
open Direct.LoaderBoundary (Allocated PidBound AvoidCert)
open Direct.FsRecovery (Bounded)
open Direct.UserImage (Post acceptable)
open Kernel.Proofs.Direct.SlotModel.ForkTame (TCert ChildCert)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {p c : Fin 16} {rs : Regs} {x y : View} {pid : BitVec 32} {n : Nat}
  {Q R : View → Prop}

structure AtIncrement (c : Fin 16) (pid : BitVec 32) (n : Nat) (Q : View → Prop) (x : View) : Prop where
  same : memLoad x.ram 0x20d1f4 32 = pid
  bound : pid.toNat ≤ 0x7ffffffe
  free : memLoad x.ram (fieldAddr c 688) 32 = 0
  store : LoaderBoundary.StoreCert x (fun y => y.ram = allocatedRam x.ram ∧
    y.regs[0] = pid.setWidth 64 ∧ ChildCert c n y (AtPublish c pid Q))

theorem AtIncrement.weaken (h : AtIncrement c pid n Q x) (f : ∀ y, Q y → R y) :
    AtIncrement c pid n R x :=
  ⟨h.same,h.bound,h.free,h.store.weaken fun _ post =>
    ⟨post.1,post.2.1,post.2.2.weaken fun _ hit => hit.weaken f⟩⟩

theorem beforeIncrement (ip : x.pc = 0x2014e1)
    (bound : PidBound x.ram) (guard : ¬pidFull x.ram)
    (free : memLoad x.ram (fieldAddr c 688) 32 = 0)
    (same : memLoad x.ram 0x20d1f4 32 = pid)
    (next : ∀ y, Allocated 0x2014f0 x y → PidBound y.ram → ChildCert c n y (AtPublish c pid Q)) :
    TCert 2 x (AtIncrement c pid n Q) := by
  have high : (memLoad x.ram 0x20d1f4 32).toNat ≤ 0x7ffffffe := Nat.le_of_not_gt guard
  apply AvoidCert.weaken (LoaderBoundary.loadIncrement ip)
  rintro z ⟨mem,store⟩
  refine ⟨by rw [mem,same],by rw [← same]; exact high,by rw [mem,free],?_⟩
  apply store.weaken
  intro y h
  exact ⟨by rw [mem]; exact h.ram,h.ax.trans (congrArg (BitVec.setWidth 64) same),next y h (h.bound bound high)⟩

def childCost (m : Ram) (p : Fin 16) := 10 + (9 + setupCost m p)

def BackedSuccess (rs : Regs) (p c : Fin 16) (x t : View) : Prop :=
  ∃ y z bp, ForkStages rs p c x y z bp t ∧ (Direct.Present x.ram → Direct.Present z.ram)

theorem successBeforeIncrementStages (pc : x.pc = 0x201497) (sp : x.regs[4] = 0x123fef0)
    (ok : x.regs[0] = 0) (regs : ForkLocals rs p c x.regs) (saved : ForkSaved rs x.ram)
    (pre : InheritSource x.ram p c) (parent : FxState.ValidSlot x.ram p)
    (pidBound : PidBound x.ram) (space : ¬pidFull x.ram) (layout : LayoutWords x.ram)
    (bound : Bounded x.ram p) (small : (cwd x.ram p).toNat < 256) :
    TCert 2690 x (AtIncrement c (memLoad x.ram 0x20d1f4 32) (childCost x.ram p) (BackedSuccess rs p c x)) := by
  apply AvoidCert.bind (k := 115) (keepPresent
    (ForkTame.Checked.SlotModel.ProcessRun.fork_fp_copy pre.diff pc sp regs ok))
  rintro y ⟨fp,backFp⟩
  apply AvoidCert.bind (k := 2) (keepPresent
    (ForkTame.Checked.SlotModel.ProcessRun.fork_trap pre.diff fp.pc fp.regs.parent fp.regs.idx))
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
  apply AvoidCert.bind (keepPresent (fieldsAfterIncrement idx src source capped alloc newBound))
  rintro v ⟨fields,backFields⟩
  have child := fp.child (trap.context fields fp.sp fp.regs (fp.saved saved)) parent
  apply (child.beforePublishStages pre.diff layout bound small).weaken
  intro _ pub
  apply pub.weaken
  rintro _ ⟨root,bp,stages,backRoot⟩
  refine ⟨v,root,bp,stages,fun pr => backRoot (backFields ?_)⟩
  rw [alloc.ram]
  exact (Write.store 0x20d1f4 (memLoad z.ram 0x20d1f4 32 + 1)).present (backTrap (backFp pr))

theorem ForkImageInput.beforeIncrementStages (a : ForkImageInput rs p c x) (h : Post p c x y)
    (ok : acceptable x.ram p c) :
    TCert 2690 y (AtIncrement c (memLoad x.ram 0x20d1f4 32) (childCost x.ram p) (BackedSuccess rs p c y)) := by
  have good : y.regs[0] = 0 := h.result.elim (fun f => f.2.1) (fun f => (f.1 ok).elim)
  have space : ¬pidFull y.ram := by unfold pidFull; rw [image_pid h]; exact a.space
  have ds := image_fds h a.pre.diff
  have small : (cwd y.ram p).toNat < 256 := by rw [image_cwd h a.pre.diff]; exact a.small
  have cert := successBeforeIncrementStages h.pc h.sp good (image_locals h a.regs) (image_saved h a.saved)
    (a.pre.frame h.roles) (image_valid h a.pre.diff a.valid) (a.pid.frame (image_counter h))
    space (h.layout a.call.layout) (descriptors_stable ds a.fds) small
  have cost : childCost y.ram p = childCost x.ram p := by
    unfold childCost setupCost
    rw [fd_cost_frame ds]
  rw [cost,image_pid h] at cert
  exact cert

end Kernel.Proofs.Direct.SlotModel.ProcessRun
