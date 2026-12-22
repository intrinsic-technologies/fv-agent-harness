import Kernel.Proofs.FamilyForkTameDescriptors

namespace Kernel.Proofs.Direct.SlotModel.ForkTame
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option Elab.async false
fork_tame SlotModel.ProcessRun.fork_fp_copy
fork_tame SlotModel.ProcessRun.fork_trap
fork_tame SlotModel.ProcessRun.fork_root
fork_tame SlotModel.ProcessRun.fork_return
end Kernel.Proofs.Direct.SlotModel.ForkTame

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.Direct.ProcessRun Kernel.Proofs.KernelObjects.Proc
open Kernel.Proofs.Direct.LoaderBoundary (AvoidCert Avoids)
open Kernel.Proofs.Direct.SlotModel.ForkTame (TCert ChildCert narrow)
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Transport
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {rs : Regs} {p c : Fin 16} {pid : BitVec 32} {x y : View} {Q R : View → Prop}

def publishedView (c : Fin 16) (x : View) : View :=
  ⟨0x2015c3,x.regs,x.flags,publishRam x.ram c⟩

structure AtPublish (c : Fin 16) (pid : BitVec 32) (Q : View → Prop) (x : View) : Prop where
  pc : x.pc = 0x2015b7
  idx : x.regs[12] = forkOff c.val
  prepared : Prepared x.ram c pid
  afterStore : TCert 7 (publishedView c x) Q
  result : ∃ t, Q t ∧ t.ram = (publishedView c x).ram

theorem AtPublish.weaken (h : AtPublish c pid Q x) (f : ∀ y, Q y → R y) :
    AtPublish c pid R x :=
  ⟨h.pc,h.idx,h.prepared,h.afterStore.weaken f,by
    obtain ⟨t,post,eq⟩ := h.result
    exact ⟨t,f t post,eq⟩⟩

theorem forkReturnWitness {n : Nat} (path : TCert n x Q) : ∃ t, Q t := by
  induction path with
  | done post => exact ⟨_,post⟩
  | issue _ _ _ _ _ ih => exact ih ⟨{},0⟩

theorem atPublishReturn (pc : x.pc = 0x2015b7) (sp : x.regs[4] = 0x123fef0)
    (idx : x.regs[12] = forkOff c.val) (r13 : x.regs[13] = rs[13])
    (prepared : Prepared x.ram c pid) (saved : ForkSaved rs x.ram) :
    AtPublish c pid (ForkReturn rs (publishRam x.ram c) (pid.setWidth 64)) x := by
  suffices path : TCert 7 (publishedView c x)
      (ForkReturn rs (publishRam x.ram c) (pid.setWidth 64)) by
    obtain ⟨t,r⟩ := forkReturnWitness path
    exact ⟨pc,idx,prepared,path,t,r,r.ram⟩
  have addr : forkOff c.val + 0x20d4c4#64 = fieldAddr c 692 := ProcRecovery.fork_field c 692
  unfold publishedView
  tame_step ip2015c3 with [Direct.RandomRun.load32X,idx,addr]
  · exact proc_input c (off := 692) (n := 4) (by decide)
  change TCert 6 ⟨0x2015cb,Vector.set x.regs 0 ((memLoad (publishRam x.ram c) (fieldAddr c 692) 32).setWidth 64),
    x.flags,publishRam x.ram c⟩ _
  rw [prepared.read_pid]
  have kept := saved.frame (publish_stack c x.ram)
  let z : View := ⟨0x2015cb,Vector.set x.regs 0 (pid.setWidth 64),x.flags,publishRam x.ram c⟩
  have back := ForkTame.Checked.SlotModel.ProcessRun.fork_return (x := z) (rs := rs) rfl
    (by simpa [z] using sp) (by simpa [z] using r13) kept
  simpa [z] using back

theorem beforePublish (diff : p ≠ c) (bound : Direct.FsRecovery.Bounded x.ram p)
    (pc : x.pc = 0x208620) (sp : x.regs[4] = 0x123fee8)
    (src : x.regs[6] = entryAddr p) (dst : x.regs[7] = entryAddr c)
    (ret : memLoad x.ram 0x123fee8 64 = 0x2015b7)
    (idx : x.regs[12] = forkOff c.val) (r13 : x.regs[13] = rs[13])
    (prepared : Prepared x.ram c pid) (saved : ForkSaved rs x.ram) :
    ChildCert c (Direct.FsRecovery.Fork.cost x.ram x.regs[5] p) x
      (AtPublish c pid (ForkReturn rs (publishRam (inheritedRam x p c) c) (pid.setWidth 64))) := by
  apply (FsRecovery.Fork.fd_fork_copyP diff bound pc sp src dst ret).weaken
  intro y h
  have mem : y.ram = inheritedRam x p c := h.ram
  rw [← mem]
  apply atPublishReturn h.pc h.sp ((h.regs 12 (by decide) (by decide)).trans idx)
    ((h.regs 13 (by decide) (by decide)).trans r13)
  · rw [mem]; exact prepared.frame (fdRoles diff bound)
  · rw [mem]; exact saved.frame (fdStack diff bound)

end Kernel.Proofs.Direct.SlotModel.ProcessRun
