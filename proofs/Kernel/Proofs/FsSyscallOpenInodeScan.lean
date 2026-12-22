import Kernel.Proofs.FamilyPathsMkdirScan
import Kernel.Proofs.AssemblyDriverCheckedAvoid
import Kernel.Proofs.FsSyscallOpenAllocSites

namespace Kernel.Proofs.Direct.SlotModel.FsRun.SysOpen
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open Kernel.Proofs.KernelObjects.Ramfs (inodeAddr inoId id_addr)
open Kernel.Proofs.Direct.LoaderBoundary (AvoidCert Avoids)
open Kernel.Proofs.Registry.PC.Mx (unchanged)
open Kernel.Proofs.Registry.PC.Avoid (OtherCert markOther)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

variable {K : Addr → Prop} {x : View} {m : Ram} {i : Nat}

structure InodeScan (m : Ram) (i : Nat) (x : View) : Prop where
  sp : x.regs[4] = 0x123fe80
  bp : x.regs[5] = 0x123fec0
  name : x.regs[12] = 0x629400
  idx : x.regs[14] = bump i
  field : x.regs[15] = Resolve.nameField i
  ram : x.ram = m

theorem scanStartA (pc : x.pc = 0x203b8f) (sp : x.regs[4] = 0x123fe80)
    (bp : x.regs[5] = 0x123fec0) (name : x.regs[6] = 0x629400) :
    OtherCert K 4 x (fun y => y.pc = 0x203ba0 ∧ InodeScan x.ram 1 y) := by
  apply AvoidCert.atPc pc
  jstep (markOther _ _ FsRun.OpenAlloc.ip203b8f rfl unchanged rfl) with []
  all_goals try exact trivial
  jstep (markOther _ _ FsRun.OpenAlloc.ip203b92 rfl unchanged rfl) with []
  all_goals try exact trivial
  jstep (markOther _ _ FsRun.OpenAlloc.ip203b98 rfl unchanged rfl) with []
  all_goals try exact trivial
  jstep (markOther _ _ FsRun.OpenAlloc.ip203b9e rfl unchanged rfl) with [Direct.Form.nop2]
  all_goals try exact trivial
  apply AvoidCert.done
  refine ⟨rfl,by simp [sp],by simp [bp],by simp [name],?_,?_,rfl⟩
  · simp [bump]
  · simp [Resolve.nameField,inodeAddr]

theorem scanProbeA (h : InodeScan m i x) (pc : x.pc = 0x203ba0) (hi : i < 256) :
    OtherCert K 4 x (fun y => y.pc = (if inoId m i = 0 then 0x203bb7 else 0x203c38) ∧
      InodeScan m i y ∧ y.regs[3] = BitVec.ofNat 64 (8296*i) ∧ y.regs[13] = inoId m i) := by
  apply AvoidCert.atPc pc
  jstep (markOther _ _ FsRun.OpenAlloc.ip203ba0 rfl unchanged rfl) with
    [h.idx,Paths.scanScale]
  all_goals try exact trivial
  jstep (markOther _ _ FsRun.OpenAlloc.ip203ba7 rfl unchanged rfl) with
    [Paths.scanBase,h.ram]
  · simpa using ((FsRecovery.Inode.inode hi).sub 0 8 (by decide)).mono fun _ => Workspace.input
  jstep (markOther _ _ FsRun.OpenAlloc.ip203bae rfl unchanged rfl) with [Direct.Form.test64]
  all_goals try exact trivial
  refine AvoidCert.jcc32 (markOther _ _ FsRun.OpenAlloc.ip203bb1 rfl unchanged rfl) 0x203c38 0x203bb7
    (by decide +kernel) rfl (by decide) rfl (.done ?_)
  refine ⟨?_,⟨?_,?_,?_,?_,?_,rfl⟩,?_,?_⟩
  · simp only [StatusFlags.ofRFLAGS_store,Paths.scanTaken,Bool.not_eq_true',beq_eq_false_iff_ne,
      ite_not]
    rfl
  all_goals simp [h.sp,h.bp,h.name,h.idx,h.field,inoId]

theorem scanAfterA (pc : x.pc = 0x203c38) :
    OtherCert K 2 x (fun y => y.pc = (if x.regs[13] = 0 then 0x203c5b else 0x203c3d) ∧
      y.regs = x.regs ∧ y.ram = x.ram) := by
  apply AvoidCert.atPc pc
  jstep (markOther _ _ FsRun.OpenAlloc.ip203c38 rfl unchanged rfl) with [Direct.Form.test64]
  all_goals try exact trivial
  refine AvoidCert.jcc (markOther _ _ FsRun.OpenAlloc.ip203c3b rfl unchanged rfl) 0x203c5b 0x203c3d
    (by decide) rfl (by decide) rfl (.done ⟨?_,rfl,rfl⟩)
  simp only [StatusFlags.ofRFLAGS_store,Direct.PrepParams.test_je,beq_iff_eq]
  rfl

theorem scanNextA (h : InodeScan m i x) (pc : x.pc = 0x203c38) (hi : i < 256)
    (id : x.regs[13] = inoId m i) (used : inoId m i ≠ 0) :
    OtherCert K 6 x (fun y => y.pc = (if i+1 = 256 then 0x203c54 else 0x203ba0) ∧
      InodeScan m (i+1) y) := by
  refine AvoidCert.bind (n := 2) (k := 4) (scanAfterA pc) ?_
  rintro y ⟨ip,reg,mem⟩
  rw [id,ite_eq_right used] at ip
  have hy : InodeScan m i y := by
    refine ⟨?_,?_,?_,?_,?_,mem.trans h.ram⟩ <;> rw [reg]
    · exact h.sp
    · exact h.bp
    · exact h.name
    · exact h.idx
    · exact h.field
  apply AvoidCert.atPc ip
  jstep (markOther _ _ FsRun.OpenAlloc.ip203c3d rfl unchanged rfl) with [hy.idx,bump_next,Direct.Form.inc64]
  all_goals try exact trivial
  jstep (markOther _ _ FsRun.OpenAlloc.ip203c40 rfl unchanged rfl) with
    [hy.field,Resolve.nameField_next]
  all_goals try exact trivial
  jstep (markOther _ _ FsRun.OpenAlloc.ip203c47 rfl unchanged rfl) with [Direct.Form.cmpImm32]
  all_goals try exact trivial
  refine AvoidCert.jcc32 (markOther _ _ FsRun.OpenAlloc.ip203c4e rfl unchanged rfl) 0x203ba0 0x203c54
    (by decide +kernel) rfl (by decide) rfl (.done ?_)
  refine ⟨?_,?_,?_,?_,?_,?_,hy.ram⟩
  · simp only [StatusFlags.ofRFLAGS_store,neq_branch,Bool.not_eq_true',beq_eq_false_iff_ne,
      ite_not,Paths.scanEnd hi,show i+1 = 256 ↔ i = 255 by omega]
    rfl
  all_goals simp [hy.sp,hy.bp,hy.name]

end Kernel.Proofs.Direct.SlotModel.FsRun.SysOpen
