import Kernel.Proofs.ProcessFilePoolForkLoop

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.PoolFork
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Proofs.Direct.ProcessRun Kernel.Proofs.KernelObjects.Proc
open Direct.UserMap (LayoutWords)
open Direct.LoaderBoundary (Allocated PidBound)
open Direct.FsRecovery (Bounded)
open Kernel.Proofs.OutsideFork.Kernel.Proofs.Direct.SlotModel.ForkTame
local notation "ChildPath" => Kernel.Proofs.Direct.ProcessFilePool.Fork.Cert
local notation "restrictPath" => Kernel.Proofs.Direct.ProcessFilePool.Fork.Cert.narrow
local notation "joinPath" => Kernel.Proofs.Direct.ProcessFilePool.Fork.Cert.bind
local notation "keepPath" => Kernel.Proofs.Direct.ProcessFilePool.Fork.Cert.keepPresent
local notation "pubWeaken" =>
  Kernel.Proofs.OutsideFork.Kernel.Proofs.Direct.SlotModel.ProcessRun.AtPublish.weaken
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 650000
variable {p c : Fin 16} {rs : Regs} {x y : View} {pid : BitVec 32}

theorem beforePublish (diff : p ≠ c) (bound : Direct.FsRecovery.Bounded x.ram p)
    (pc : x.pc = 0x208620) (sp : x.regs[4] = 0x123fee8)
    (src : x.regs[6] = entryAddr p) (dst : x.regs[7] = entryAddr c)
    (ret : memLoad x.ram 0x123fee8 64 = 0x2015b7)
    (idx : x.regs[12] = forkOff c.val) (r13 : x.regs[13] = rs[13])
    (prepared : Prepared x.ram c pid) (saved : ForkSaved rs x.ram) :
    ChildPath c (Direct.FsRecovery.Fork.cost x.ram x.regs[5] p) x
      (Direct.ProcessOutside.Fork.AtPublish c pid (ForkReturn rs (publishRam (inheritedRam x p c) c) (pid.setWidth 64))) := by
  apply (FsRecovery.Fork.PoolFork.fd_fork_copyP diff bound pc sp src dst ret).weaken
  intro y h
  have mem : y.ram = inheritedRam x p c := h.ram
  rw [← mem]
  apply Kernel.Proofs.OutsideFork.Kernel.Proofs.Direct.SlotModel.ProcessRun.atPublishReturn h.pc h.sp ((h.regs 12 (by decide) (by decide)).trans idx)
    ((h.regs 13 (by decide) (by decide)).trans r13)
  · rw [mem]; exact prepared.frame (fdRoles diff bound)
  · rw [mem]; exact saved.frame (fdStack diff bound)

theorem directoryBeforePublish (pc : x.pc = 0x201591) (sp : x.regs[4] = 0x123fef0)
    (a : ForkLocals rs p c x.regs) (small : (cwd x.ram p).toNat < 256)
    (diff : p ≠ c) (bound : Bounded x.ram p)
    (prepared : Prepared x.ram c pid) (saved : ForkSaved rs x.ram) :
    let t := cwdRam x.ram p c
    ChildPath c (7 + Direct.FsRecovery.Fork.cost t x.regs[5] p) x
      (Direct.ProcessOutside.Fork.AtPublish c pid (ForkReturn rs (publishRam (Direct.FsRecovery.Fork.output t x.regs[5] p c) c)
        (pid.setWidth 64))) := by
  dsimp only
  apply joinPath (restrictPath c (Checked.SlotModel.ProcessRun.fork_to_files pc sp a small))
  intro y call
  have fr : Frame (outsideCwd c) x.ram y.ram := call.ram.symm ▸ cwd_frame c small
  have descriptors : Bounded y.ram p := by
    apply descriptors_stable _ bound
    refine fr.mono ?_
    intro q hq
    unfold outsideCwd Window
    unfold Window at hq
    by_cases same : p.val = c.val <;> refine ⟨?_,?_,?_⟩ <;> omega
  have roles : Frame RoleBytes x.ram y.ram := by
    refine fr.mono ?_
    rintro q ⟨i,hq⟩
    unfold outsideCwd Window
    unfold Window at hq
    by_cases same : i.val = c.val <;> refine ⟨?_,?_,?_⟩ <;> omega
  have stack : Frame (Window 0x123fef0 48) x.ram y.ram := by
    refine fr.mono ?_
    intro q hq
    unfold outsideCwd Window
    unfold Window at hq
    refine ⟨?_,?_,?_⟩ <;> omega
  have ret := beforePublish diff descriptors call.pc call.sp call.src call.dst call.ret
    call.idx call.r13 (prepared.frame roles) (saved.frame stack)
  unfold inheritedRam at ret
  rw [call.ram,call.bp] at ret
  exact ret

theorem installBeforePublish (pc : x.pc = 0x201550) (sp : x.regs[4] = 0x123fef0)
    (a : ForkLocals rs p c x.regs) (root : x.regs[0] = c6iMetalLayout.slotPml4 c)
    (small : (cwd x.ram p).toNat < 256) (diff : p ≠ c) (bound : Bounded x.ram p)
    (prepared : Prepared x.ram c pid) (saved : ForkSaved rs x.ram) :
    ChildPath c (setupCost x.ram p) x
      (Direct.ProcessOutside.Fork.AtPublish c pid (fun z => ∃ bp, ForkReturn rs (tailRam x.ram bp p c) (pid.setWidth 64) z)) := by
  unfold setupCost
  apply joinPath (restrictPath c (Checked.SlotModel.ProcessRun.fork_install pc sp a root))
  intro y h
  have ds : Frame (fdBytes p) x.ram y.ram := h.ram.symm ▸ context_fds x.ram p c p
  have hi : (cwd y.ram p).toNat < 256 := by rw [h.ram,context_cwd]; exact small
  have cert := directoryBeforePublish h.pc h.sp h.regs hi diff (descriptors_stable ds bound)
    (prepared.frame h.roles) (saved.frame h.stack)
  dsimp only at cert
  rw [fd_cost (ds.trans (cwd_fds c p hi)),h.ram] at cert
  exact cert.weaken fun _ hit => pubWeaken hit fun _ post => ⟨y.regs[5],post⟩

theorem beforePublishStages (a : ForkChild rs p c x y) (diff : p ≠ c)
    (layout : LayoutWords x.ram) (bound : Bounded x.ram p) (small : (cwd x.ram p).toNat < 256) :
    ChildPath c (9 + setupCost x.ram p) y
      (Direct.ProcessOutside.Fork.AtPublish c (memLoad x.ram 0x20d1f4 32) (fun t => ∃ z bp,
        ForkStages rs p c x y z bp t ∧ (Direct.Present y.ram → Direct.Present z.ram))) := by
  apply joinPath (keepPath (restrictPath c
    (Checked.SlotModel.ProcessRun.fork_root a.pc a.sp a.regs (a.layout layout))))
  rintro z ⟨b,back⟩
  have fr := a.to_install b
  have hi : (cwd z.ram p).toNat < 256 := by rw [install_cwd fr]; exact small
  have fds := install_fds fr p
  have ds := descriptors_stable fds bound
  have cert := installBeforePublish b.pc b.sp b.regs b.ax hi diff ds (a.prepared.frame b.roles) (b.saved a.saved)
  have cost : setupCost z.ram p = setupCost x.ram p := by unfold setupCost; rw [fd_cost_frame fds]
  rw [cost] at cert
  apply cert.weaken
  intro _ publish
  apply pubWeaken publish
  rintro t ⟨bp,done⟩
  exact ⟨z,bp,⟨a,b,diff,hi,ds,done⟩,back⟩

theorem fieldsAfterIncrement (idx : x.regs[12] = forkOff c.val)
    (src : x.regs[3] = entryAddr p) (pre : InheritSource x.ram p c)
    (bound : PidBound x.ram) (h : Allocated 0x2014f0 x y) (newBound : PidBound y.ram) :
    ChildPath c 10 y (ChildFields x p c) := by
  have nz : memLoad x.ram 0x20d1f4 32 ≠ 0 := by
    intro bad
    have lo := bound.1
    rw [bad] at lo
    revert lo
    decide
  have fr : Frame RoleBytes x.ram y.ram := by rw [h.ram]; exact pid_roles _ _
  apply Kernel.Proofs.Direct.ProcessFilePool.Fork.Cert.weaken (inheritK h.pc ((h.rest 12 (by decide) (by decide) (by decide)).trans idx)
    ((h.rest 3 (by decide) (by decide) (by decide)).trans src) h.ax (pre.frame fr) nz)
  intro z g
  refine ⟨g.pc,?_,?_,g.prepared,g.ppid.trans ?_,?_⟩
  · intro j hj keep
    simp at keep
    exact (g.regs j hj (by simp [keep.1])).trans (h.rest j hj keep.1 keep.2)
  · rw [g.ram,h.ram]
    rfl
  · exact fr.load (role_inside p (by decide) (by decide))
  · rw [g.ram]
    exact inherit_bound newBound _ _ _

end Kernel.Proofs.Direct.SlotModel.ProcessRun.PoolFork
