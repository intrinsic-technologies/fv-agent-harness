import Kernel.Proofs.FamilyPathsMkdirDecision

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Paths
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Proofs.Direct.ProcessRun (Regs entryAddr fieldAddr)
open Kernel.Proofs.KernelObjects.Ramfs (inodeAddr inoMode inoNlink inoUid nlink_addr)
open Kernel.Proofs.Registry.PC.Mx (mark unchanged)
open Kernel.Proofs.Registry.PC.Journal (above)
open Direct.LoaderBoundary (AvoidCert)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {i : Fin 16} {rs : Regs} {m : Ram} {x y : View} {d : Nat}

def parentRam (m : Ram) (d : Nat) : Ram :=
  memStore m 0x123fec8 ((BitVec.ofNat 32 d).setWidth 64)

theorem linkEa (d : Nat) :
    BitVec.ofNat 64 (8296*d) + 0x222afc#64 = inodeAddr d + 28#64 := nlink_addr d

structure MkdirLink (i : Fin 16) (rs : Regs) (m : Ram) (d : Nat) (y : View) : Prop where
  pc : y.pc = if inoNlink (parentRam m d) d = 0 then 0x20479f else 0x204675
  sp : y.regs[4] = 0x123fec0
  bp : y.regs[5] = 0x123ff10
  bx : y.regs[3] = entryAddr i
  mode : y.regs[14] = rs[2]
  offset : y.regs[0] = BitVec.ofNat 64 (8296*d)
  ram : y.ram = parentRam m d

theorem MkdirParent.link (h : MkdirParent i rs m x) (hi : d < 256)
    (word : memLoad m 0x123fedc#64 32 = BitVec.ofNat 32 d) :
    Registry.PC.Journal.Cert 5 x (MkdirLink i rs m d) := by
  apply AvoidCert.atPc h.pc
  jstep (mark _ _ ip20465a rfl unchanged) with [h.bp,h.ram,word]
  · slot_guard [h.bp]
  jstep (mark _ _ ip20465d rfl unchanged) with [h.bp]
  · slot_guard [h.bp]
  · refine above ?_ ?_ <;> simp only [BitVec.reduceToNat] <;> omega
  jstep (mark _ _ ip204661 rfl unchanged) with [Open.Mode.scale hi]
  jstep (mark _ _ ip204668 rfl unchanged) with
    [Direct.Form.cmpMem32Imm8,Direct.ProcessRun.cmpDword,linkEa]
  · exact ((FsRecovery.Inode.inode hi).sub 28 4 (by decide)).mono fun _ => Workspace.input
  refine AvoidCert.jcc32 (mark _ _ ip20466f rfl unchanged) 0x20479f 0x204675
    (by decide +kernel) rfl (by decide) rfl (.done ?_)
  refine ⟨?_,?_,?_,?_,?_,?_,rfl⟩
  · simp only [StatusFlags.ofRFLAGS_store,Direct.PrepParams.cmp_je,beq_iff_eq]
    rfl
  all_goals simp [h.sp,h.bp,h.bx,h.mode]

theorem mkdirNoParent (pc : x.pc = 0x20479f) :
    Registry.PC.Journal.Cert 2 x (fun y =>
      y.pc = 0x20462d ∧ y.regs[4] = x.regs[4] ∧ y.regs[0] = 0xfffffffffffffffe ∧
      y.ram = x.ram) := by
  apply AvoidCert.atPc pc
  jstep (mark _ _ ip20479f rfl unchanged) with []
  refine AvoidCert.jump (mark _ _ ip2047a6 rfl unchanged) 0x20462d
    (by decide +kernel) (by decide) rfl (.done ⟨rfl,by simp,by simp,rfl⟩)

def callerUid (i : Fin 16) (m : Ram) : BitVec 32 := memLoad m (fieldAddr i 700) 32

def uidRam (i : Fin 16) (m : Ram) : Ram := memStore m 0x123fee4 (callerUid i m)

def deniedBits (i : Fin 16) (m : Ram) (d : Nat) : BitVec 8 :=
  let mode := inoMode m d
  let uid := callerUid i m
  let owner := inoUid (uidRam i m) d
  (notSpec (if owner = uid then (mode.setWidth 64 >>> 6).setWidth 32 else mode)).setWidth 8

structure MkdirAccess (i : Fin 16) (rs : Regs) (m : Ram) (d : Nat) (y : View) : Prop where
  pc : y.pc = 0x20469b
  sp : y.regs[4] = 0x123fec0
  bp : y.regs[5] = 0x123ff10
  mode : y.regs[14] = rs[2]
  dl : y.regs[2].setWidth 8 = deniedBits i m d
  error : y.regs[0] = 0xfffffffffffffff3
  ram : y.ram = uidRam i m

theorem MkdirLink.access (h : MkdirLink i rs m d x) (hi : d < 256)
    (live : inoNlink (parentRam m d) d ≠ 0) :
    Registry.PC.Journal.Cert 9 x (MkdirAccess i rs (parentRam m d) d) := by
  apply AvoidCert.atPc (h.pc.trans (ite_eq_right live))
  jstep (mark _ _ ip204675 rfl unchanged) with [h.bx,h.ram]
  · exact ProcessRun.proc_input i (off := 700) (n := 4) (by decide)
  jstep (mark _ _ ip20467b rfl unchanged) with [h.offset,Open.Mode.modeEa]
  · exact ((FsRecovery.Inode.inode hi).sub 16 4 (by decide)).mono fun _ => Workspace.input
  jstep (mark _ _ ip204681 rfl unchanged) with []
  jstep (mark _ _ ip204683 rfl unchanged) with [Direct.Form.shr32,Direct.Form.ShiftKind.fixed,
    Direct.Form.ShiftKind.result,Direct.Form.shr_bits,Direct.Form.shr_zero_flags]
  jstep (mark _ _ ip204686 rfl unchanged) with [h.bp]
  · slot_guard [h.bp]
  · refine above ?_ ?_ <;> simp only [BitVec.reduceToNat] <;> omega
  jstep (mark _ _ ip204689 rfl unchanged) with
    [Direct.Form.cmpMem32Reg,Direct.UserMap.cmpMem32Reg,h.offset,Resolve.uidEa]
  · exact ((FsRecovery.Inode.inode hi).sub 20 4 (by decide)).mono fun _ => Workspace.input
  jstep (mark _ _ ip20468f rfl unchanged) with [Direct.PrepMap.cmov32]
  jstep (mark _ _ ip204692 rfl unchanged) with [Direct.Form.not32,Direct.PrepMap.not32]
  jstep (mark _ _ ip204694 rfl unchanged) with []
  apply AvoidCert.done
  refine ⟨rfl,?_,?_,?_,?_,by simp,?_⟩
  · simp [h.sp]
  · simp [h.bp]
  · simp [h.mode]
  · have ne (a b : BitVec 32) : condHolds (5#4) (cmpSpec a b) = !(a == b) := neq_branch a b
    simp [deniedBits,inoUid,inoMode,uidRam,callerUid,fieldAddr,ne]
    rfl
  · simp [uidRam,callerUid,fieldAddr]

theorem dlByte (x : View) : Direct.Form.ImmMode.legacy.byte 0xc2 x = x.regs[2].setWidth 8 := rfl

theorem mkdirDeniedBranch (af : Bool) (v mask : BitVec 8) :
    condHolds 5 (testSpec af v mask) = !(v &&& mask == 0) := rfl

theorem MkdirAccess.check (h : MkdirAccess i rs m d x) :
    Registry.PC.Journal.Cert 2 x (fun y =>
      y.pc = (if deniedBits i m d &&& 3 = 0 then 0x2046a0 else 0x20462d) ∧
      y.regs = x.regs ∧ y.ram = x.ram) := by
  apply AvoidCert.atPc h.pc
  jstep (mark _ _ ip20469b rfl unchanged) with [Direct.Form.testF6,dlByte,h.dl]
  refine AvoidCert.jcc (mark _ _ ip20469e rfl unchanged) 0x20462d 0x2046a0
    (by decide +kernel) rfl (by decide) rfl (.done ⟨?_,rfl,rfl⟩)
  simp only [StatusFlags.ofRFLAGS_store,mkdirDeniedBranch,Bool.not_eq_true',beq_eq_false_iff_ne,ite_not]
  rfl

end Kernel.Proofs.Direct.SlotModel.FsRun.Paths
