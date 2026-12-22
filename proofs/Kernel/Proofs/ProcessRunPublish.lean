import Kernel.Proofs.ProcessRunForkStack
import Kernel.Proofs.FsRecoverySlotFork
import Kernel.Proofs.ScheduleRunMode
import Kernel.Proofs.ProcessRunStores

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.Direct.ProcessRun Kernel.Proofs.KernelObjects.Proc
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Transport
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

theorem ip2015b7 : Site 0x2015b7 (Form.storeImm32 0x41 (.sib 12 none 0 (.d32 0x20d4c0)) 1) :=
  ⟨Form.storeImm32_ok _ _ _ (by unfold RexNoWPrefix; decide)
    (by unfold AddrMode.Valid; decide) rfl rfl,Form.storeImm32_local _ _ _,
    by decide +kernel,by intro s t; rfl⟩

theorem ip2015c3 : Site 0x2015c3 (Direct.RandomRun.load32X 0x41 0 (.sib 12 none 0 (.d32 0x20d4c4))) :=
  ⟨RandomRun.load32X_ok _ _ _ (by unfold RexNoWPrefix; decide)
    (by unfold AddrMode.Valid; decide) rfl rfl,Direct.RandomRun.load32X_local _ _ _,
    by decide +kernel,by intro s t; rfl⟩

structure Prepared (m : Ram) (c : Fin 16) (pid : BitVec 32) : Prop where
  big : 3 ≤ c.val
  nonzero : pid ≠ 0
  free : memLoad m (fieldAddr c 688) 32 = 0
  id : memLoad m (fieldAddr c 692) 32 = pid
  uid : memLoad m (fieldAddr c 700) 32 = 2
  net : memLoad m (fieldAddr c 704) 32 = 0
  fs : memLoad m (fieldAddr c 708) 32 = 1
  fork : memLoad m (fieldAddr c 712) 32 = 1

variable {rs : Regs} {p c : Fin 16} {pid : BitVec 32} {m n : Ram} {x y : View}

theorem Prepared.frame (h : Prepared m c pid) (fr : Frame RoleBytes m n) :
    Prepared n c pid := by
  have read (k : Nat) (lo : 688 ≤ k) (hi : k ≤ 712) :
      memLoad n (fieldAddr c k) 32 = memLoad m (fieldAddr c k) 32 :=
    fr.load (role_inside c lo hi)
  exact ⟨h.big,h.nonzero,(read _ (by decide) (by decide)).trans h.free,
    (read _ (by decide) (by decide)).trans h.id,(read _ (by decide) (by decide)).trans h.uid,
    (read _ (by decide) (by decide)).trans h.net,(read _ (by decide) (by decide)).trans h.fs,
    (read _ (by decide) (by decide)).trans h.fork⟩

theorem Prepared.publish {b t : PlatformState} (h : Prepared m c pid)
    (fr : Frame RoleBytes m b.cpu.external) (w : ProcStore b t c 688 1#32) :
    RoleStep b t ∧ field t c lm.procStateOff = 1 := by
  have read (k : Nat) (lo : 688 ≤ k) (hi : k ≤ 712) :
      (field b c k).toBitVec = memLoad m (fieldAddr c k) 32 := role_read fr c lo hi
  apply RoleStep.publish w h.big
  · exact UInt32.toBitVec_inj.mp ((read 688 (by decide) (by decide)).trans h.free)
  · refine ⟨?_,UInt32.toBitVec_inj.mp ((read 700 (by decide) (by decide)).trans h.uid),
      UInt32.toBitVec_inj.mp ((read 704 (by decide) (by decide)).trans h.net),
      UInt32.toBitVec_inj.mp ((read 708 (by decide) (by decide)).trans h.fs),
      UInt32.toBitVec_inj.mp ((read 712 (by decide) (by decide)).trans h.fork)⟩
    intro bad
    exact h.nonzero (((read 692 (by decide) (by decide)).trans h.id).symm.trans
      (congrArg UInt32.toBitVec bad))

def publishRam (m : Ram) (c : Fin 16) := memStore m (fieldAddr c 688) 1#32

theorem publish_stack (c : Fin 16) (m : Ram) :
    Frame (Window 0x123fef0 48) m (publishRam m c) := by
  refine Frame.afterWrite _ _ _ (Frame.refl _) ?_ ?_
  · rw [field_nat c (by decide)]
    omega
  · intro q inStack _ hi
    rw [field_nat c (by decide)] at hi
    unfold Window at inStack
    omega

theorem publish_word (c : Fin 16) (m : Ram) :
    memLoad (publishRam m c) (fieldAddr c 688) 32 = 1 :=
  read_back _ _ _ (by decide) (by decide)

theorem Prepared.read_pid (h : Prepared m c pid) :
    memLoad (publishRam m c) (fieldAddr c 692) 32 = pid := by
  refine (read_past _ _ _ _ _ ?_).trans h.id
  unfold Separate
  rw [field_nat c (by decide),field_nat c (by decide)]
  omega

theorem publish_and_return (pc : x.pc = 0x2015b7) (sp : x.regs[4] = 0x123fef0)
    (idx : x.regs[12] = forkOff c.val) (r13 : x.regs[13] = rs[13])
    (prepared : Prepared x.ram c pid) (saved : ForkSaved rs x.ram) :
    Cert 8 x (ForkReturn rs (publishRam x.ram c) (pid.setWidth 64)) := by
  have state : forkOff c.val + 0x20d4c0#64 = fieldAddr c 688 := ProcRecovery.fork_field c 688
  have addr : forkOff c.val + 0x20d4c4#64 = fieldAddr c 692 := ProcRecovery.fork_field c 692
  apply Cert.atPc pc
  slot_step ip2015b7 with [idx,state]
  · exact proc_write c (off := 688) (n := 4) (by decide)
  slot_step ip2015c3 with [Direct.RandomRun.load32X,idx,addr]
  · exact proc_input c (off := 692) (n := 4) (by decide)
  change Cert 6 ⟨0x2015cb,Vector.set x.regs 0 ((memLoad (publishRam x.ram c) (fieldAddr c 692) 32).setWidth 64),
    x.flags,publishRam x.ram c⟩ _
  rw [prepared.read_pid]
  have kept := saved.frame (publish_stack c x.ram)
  let z : View := ⟨0x2015cb,Vector.set x.regs 0 (pid.setWidth 64),x.flags,publishRam x.ram c⟩
  have back := fork_return (x := z) (rs := rs) rfl (by simpa [z] using sp)
    (by simpa [z] using r13) kept
  simpa [z] using back

def inheritedRam (x : View) (p c : Fin 16) :=
  Direct.FsRecovery.Fork.output x.ram x.regs[5] p c

theorem fdRoles (diff : p ≠ c) (bound : Direct.FsRecovery.Bounded x.ram p) :
    Frame RoleBytes x.ram (inheritedRam x p c) := by
  apply (Direct.FsRecovery.Fork.output_proc diff bound x.regs[5]).mono
  rintro q ⟨i,h⟩
  refine ⟨i,?_⟩
  unfold Window at *
  omega

theorem fdStack (diff : p ≠ c) (bound : Direct.FsRecovery.Bounded x.ram p) :
    Frame (Window 0x123fef0 48) x.ram (inheritedRam x p c) := by
  apply (Direct.FsRecovery.Fork.output_frame diff bound x.regs[5]).mono
  intro q h
  unfold Window at h
  exact ⟨⟨.inr (by omega),fun _ _ => .inr (by omega)⟩,.inr (by omega)⟩

theorem fork_finish (diff : p ≠ c) (bound : Direct.FsRecovery.Bounded x.ram p)
    (pc : x.pc = 0x208620) (sp : x.regs[4] = 0x123fee8)
    (src : x.regs[6] = entryAddr p) (dst : x.regs[7] = entryAddr c)
    (ret : memLoad x.ram 0x123fee8 64 = 0x2015b7)
    (idx : x.regs[12] = forkOff c.val) (r13 : x.regs[13] = rs[13])
    (prepared : Prepared x.ram c pid) (saved : ForkSaved rs x.ram) :
    Cert (Direct.FsRecovery.Fork.cost x.ram x.regs[5] p + 8) x
      (ForkReturn rs (publishRam (inheritedRam x p c) c) (pid.setWidth 64)) := by
  apply Cert.bind (FsRecovery.Fork.fd_fork_copy diff bound pc sp src dst ret)
  intro y h
  have mem : y.ram = inheritedRam x p c := h.ram
  rw [← mem]
  apply publish_and_return h.pc h.sp ((h.regs 12 (by decide) (by decide)).trans idx)
    ((h.regs 13 (by decide) (by decide)).trans r13)
  · rw [mem]; exact prepared.frame (fdRoles diff bound)
  · rw [mem]; exact saved.frame (fdStack diff bound)

end Kernel.Proofs.Direct.SlotModel.ProcessRun
