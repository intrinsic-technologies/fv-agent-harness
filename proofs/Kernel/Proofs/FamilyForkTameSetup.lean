import Kernel.Proofs.FamilyForkTamePublish

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Proofs.Direct.ProcessRun Kernel.Proofs.KernelObjects.Proc
open Direct.UserMap (LayoutWords)
open Direct.LoaderBoundary (Allocated PidBound AvoidCert)
open Direct.FsRecovery (Bounded)
open Kernel.Proofs.Direct.SlotModel.ForkTame (TCert ChildCert narrow)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {p c : Fin 16} {rs : Regs} {x y : View} {pid : BitVec 32}

theorem directoryBeforePublish (pc : x.pc = 0x201591) (sp : x.regs[4] = 0x123fef0)
    (a : ForkLocals rs p c x.regs) (small : (cwd x.ram p).toNat < 256)
    (diff : p ≠ c) (bound : Bounded x.ram p)
    (prepared : Prepared x.ram c pid) (saved : ForkSaved rs x.ram) :
    let t := cwdRam x.ram p c
    ChildCert c (7 + Direct.FsRecovery.Fork.cost t x.regs[5] p) x
      (AtPublish c pid (ForkReturn rs (publishRam (Direct.FsRecovery.Fork.output t x.regs[5] p c) c)
        (pid.setWidth 64))) := by
  dsimp only
  apply AvoidCert.bind (narrow c (ForkTame.Checked.SlotModel.ProcessRun.fork_to_files pc sp a small))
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

def setupCost (m : Ram) (p : Fin 16) := 8 + (7 + fdCost m p)

theorem installBeforePublish (pc : x.pc = 0x201550) (sp : x.regs[4] = 0x123fef0)
    (a : ForkLocals rs p c x.regs) (root : x.regs[0] = c6iMetalLayout.slotPml4 c)
    (small : (cwd x.ram p).toNat < 256) (diff : p ≠ c) (bound : Bounded x.ram p)
    (prepared : Prepared x.ram c pid) (saved : ForkSaved rs x.ram) :
    ChildCert c (setupCost x.ram p) x
      (AtPublish c pid (fun z => ∃ bp, ForkReturn rs (tailRam x.ram bp p c) (pid.setWidth 64) z)) := by
  unfold setupCost
  apply AvoidCert.bind (narrow c (ForkTame.Checked.SlotModel.ProcessRun.fork_install pc sp a root))
  intro y h
  have ds : Frame (fdBytes p) x.ram y.ram := h.ram.symm ▸ context_fds x.ram p c p
  have hi : (cwd y.ram p).toNat < 256 := by rw [h.ram,context_cwd]; exact small
  have cert := directoryBeforePublish h.pc h.sp h.regs hi diff (descriptors_stable ds bound)
    (prepared.frame h.roles) (saved.frame h.stack)
  dsimp only at cert
  rw [fd_cost (ds.trans (cwd_fds c p hi)),h.ram] at cert
  exact cert.weaken fun _ hit => hit.weaken fun _ post => ⟨y.regs[5],post⟩

theorem keepPresent {P : Addr → Prop} {S : Addr → Form → Prop} {n : Nat} {Q : View → Prop}
    (code : AvoidCert P S n x Q) :
    AvoidCert P S n x (fun v => Q v ∧ (Direct.Present x.ram → Direct.Present v.ram)) := by
  induction code with
  | done post => exact .done ⟨post,id⟩
  | @issue n x Q pc op site ip guard safe _ ih =>
    refine .issue site ip guard safe fun sample => (ih sample).weaken ?_
    exact fun _ post => ⟨post.1,fun pr => post.2 ((op.eval x sample).write.present pr)⟩

theorem ForkChild.beforePublishStages (a : ForkChild rs p c x y) (diff : p ≠ c)
    (layout : LayoutWords x.ram) (bound : Bounded x.ram p) (small : (cwd x.ram p).toNat < 256) :
    ChildCert c (9 + setupCost x.ram p) y
      (AtPublish c (memLoad x.ram 0x20d1f4 32) (fun t => ∃ z bp,
        ForkStages rs p c x y z bp t ∧ (Direct.Present y.ram → Direct.Present z.ram))) := by
  apply AvoidCert.bind (keepPresent (narrow c
    (ForkTame.Checked.SlotModel.ProcessRun.fork_root a.pc a.sp a.regs (a.layout layout))))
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
  apply publish.weaken
  rintro t ⟨bp,done⟩
  exact ⟨z,bp,⟨a,b,diff,hi,ds,done⟩,back⟩

theorem fieldsAfterIncrement (idx : x.regs[12] = forkOff c.val)
    (src : x.regs[3] = entryAddr p) (pre : InheritSource x.ram p c)
    (bound : PidBound x.ram) (h : Allocated 0x2014f0 x y) (newBound : PidBound y.ram) :
    ChildCert c 10 y (ChildFields x p c) := by
  have nz : memLoad x.ram 0x20d1f4 32 ≠ 0 := by
    intro bad
    have lo := bound.1
    rw [bad] at lo
    revert lo
    decide
  have fr : Frame RoleBytes x.ram y.ram := by rw [h.ram]; exact pid_roles _ _
  apply AvoidCert.weaken (inheritK h.pc ((h.rest 12 (by decide) (by decide) (by decide)).trans idx)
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

end Kernel.Proofs.Direct.SlotModel.ProcessRun
