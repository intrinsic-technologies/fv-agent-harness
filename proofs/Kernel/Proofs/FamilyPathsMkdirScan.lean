import Kernel.Proofs.FamilyPathsMkdirLimit

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Paths
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Proofs.KernelObjects.Ramfs (inodeAddr inoId id_addr)
open Kernel.Proofs.Registry.PC.Mx (mark unchanged)
open Direct.LoaderBoundary (AvoidCert)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {m : Ram} {x : View} {i : Nat}

def mkdirMode (v : Addr) : Addr := ((v.setWidth 32 &&& 0x1ff#32) ||| 0x4000#32).setWidth 64

def modeRam (m : Ram) (v : Addr) : Ram := memStore m 0x123fed0 (mkdirMode v)

structure MkdirScan (m : Ram) (i : Nat) (x : View) : Prop where
  sp : x.regs[4] = 0x123fec0
  bp : x.regs[5] = 0x123ff10
  name : x.regs[12] = Resolve.nameField i
  idx : x.regs[13] = bump i
  ram : x.ram = m

theorem mkdirStart (pc : x.pc = 0x2046b5) (sp : x.regs[4] = 0x123fec0)
    (bp : x.regs[5] = 0x123ff10) :
    Registry.PC.Journal.Cert 6 x (fun y =>
      y.pc = 0x2046e0 ∧ MkdirScan (modeRam x.ram x.regs[14]) 1 y) := by
  apply AvoidCert.atPc pc
  jstep (mark _ _ ip2046b5 rfl unchanged) with [Direct.Form.imm81,Direct.Form.immGroup,
    Direct.Form.ImmMode.code,Direct.Form.ImmMode.width,Direct.Form.ImmMode.word,
    Direct.Form.ImmMode.rm,Direct.UserMap.and_value]
  jstep (mark _ _ ip2046bc rfl unchanged) with [Direct.Form.imm81,Direct.Form.immGroup,
    Direct.Form.ImmMode.code,Direct.Form.ImmMode.width,Direct.Form.ImmMode.word,
    Direct.Form.ImmMode.rm,KernelObjects.Ramfs.zext32_low]
  jstep (mark _ _ ip2046c3 rfl unchanged) with []
  jstep (mark _ _ ip2046c9 rfl unchanged) with []
  jstep (mark _ _ ip2046cf rfl unchanged) with [bp]
  · slot_guard [bp]
  · refine Registry.PC.Journal.above ?_ ?_ <;> simp only [BitVec.reduceToNat] <;> omega
  jstep (mark _ _ ip2046d3 rfl unchanged) with []
  apply AvoidCert.done
  refine ⟨rfl,by simp [sp],by simp [bp],?_,?_,?_⟩
  · simp [Resolve.nameField,inodeAddr]
  · simp [bump]
  · simp [modeRam,mkdirMode]

structure MkdirTested (m : Ram) (i : Nat) (x : View) : Prop extends MkdirScan m i x where
  bx : x.regs[3] = BitVec.ofNat 64 (8296*i)
  id : x.regs[15] = inoId m i

theorem scanScale (i : Nat) : bump i * 8296#64 = BitVec.ofNat 64 (8296*i) := by
  rw [BitVec.ofNat_mul,BitVec.mul_comm]
  rfl

theorem scanBase (i : Nat) :
    BitVec.ofNat 64 (8296*i) + 0x222ae0#64 = inodeAddr i := id_addr i

theorem scanTaken (af : Bool) (v : Addr) : condHolds 5 (testSpec af v v) = !(v == 0) := by
  change (!(v &&& v == 0)) = _
  rw [BitVec.and_self]

theorem MkdirScan.probe (h : MkdirScan m i x) (pc : x.pc = 0x2046e0) (hi : i < 256) :
    Registry.PC.Journal.Cert 4 x (fun y =>
      y.pc = (if inoId m i = 0 then 0x2046f7 else 0x20477a) ∧ MkdirTested m i y) := by
  apply AvoidCert.atPc pc
  jstep (mark _ _ ip2046e0 rfl unchanged) with [h.idx,scanScale]
  jstep (mark _ _ ip2046e7 rfl unchanged) with [scanBase,h.ram]
  · simpa using ((FsRecovery.Inode.inode hi).sub 0 8 (by decide)).mono fun _ => Workspace.input
  jstep (mark _ _ ip2046ee rfl unchanged) with []
  refine AvoidCert.jcc32 (mark _ _ ip2046f1 rfl unchanged) 0x20477a 0x2046f7
    (by decide +kernel) rfl (by decide) rfl (.done ?_)
  refine ⟨?_,⟨?_,?_,?_,?_,rfl⟩,?_,?_⟩
  · simp only [StatusFlags.ofRFLAGS_store,scanTaken,Bool.not_eq_true',beq_eq_false_iff_ne,ite_not]
    rfl
  all_goals simp [h.sp,h.bp,h.name,h.idx,inoId]

theorem mkdirAfterName (pc : x.pc = 0x20477a) :
    Registry.PC.Journal.Cert 2 x (fun y =>
      y.pc = (if x.regs[15] = 0 then 0x2047ab else 0x20477f) ∧
      y.regs = x.regs ∧ y.ram = x.ram) := by
  apply AvoidCert.atPc pc
  jstep (mark _ _ ip20477a rfl unchanged) with []
  refine AvoidCert.jcc (mark _ _ ip20477d rfl unchanged) 0x2047ab 0x20477f
    (by decide) rfl (by decide) rfl (.done ⟨?_,rfl,rfl⟩)
  simp only [StatusFlags.ofRFLAGS_store,Direct.PrepParams.test_je,beq_iff_eq]
  rfl

theorem scanEnd (hi : i < 256) : bump (i+1) = 0x100#64 ↔ i+1 = 256 := by
  rw [← BitVec.toNat_inj,show (bump (i+1)).toNat = i+1 from addr_nat (by omega)]
  rfl

theorem MkdirTested.occupied (h : MkdirTested m i x) (pc : x.pc = 0x20477a) (hi : i < 256)
    (used : inoId m i ≠ 0) :
    Registry.PC.Journal.Cert 6 x (fun y =>
      y.pc = (if i+1 = 256 then 0x204796 else 0x2046e0) ∧ MkdirScan m (i+1) y) := by
  refine (mkdirAfterName pc).bind (m := 4) ?_
  rintro y ⟨ip,reg,mem⟩
  rw [h.id,ite_eq_right used] at ip
  apply AvoidCert.atPc ip
  jstep (mark _ _ ip20477f rfl unchanged) with [reg,h.idx,bump_next]
  jstep (mark _ _ ip204782 rfl unchanged) with [h.name,Resolve.nameField_next]
  jstep (mark _ _ ip204789 rfl unchanged) with []
  refine AvoidCert.jcc32 (mark _ _ ip204790 rfl unchanged) 0x2046e0 0x204796
    (by decide +kernel) rfl (by decide) rfl (.done ?_)
  refine ⟨?_,?_,?_,?_,?_,mem.trans h.ram⟩
  · simp only [StatusFlags.ofRFLAGS_store,neq_branch,Bool.not_eq_true',beq_eq_false_iff_ne,
      ite_not,scanEnd hi,show i+1 = 256 ↔ i = 255 by omega]
    rfl
  all_goals simp [h.sp,h.bp]

end Kernel.Proofs.Direct.SlotModel.FsRun.Paths
