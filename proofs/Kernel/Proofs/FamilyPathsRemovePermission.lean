import Kernel.Proofs.FamilyPathsRemoveGuard

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Paths.Remove
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Proofs.Direct.ProcessRun (Regs fieldAddr)
open Kernel.Proofs.KernelObjects.Ramfs (inoMode inoUid)
open Kernel.Proofs.Registry.PC
open Kernel.Proofs.Registry.PC.Avoid (markOther)
open Kernel.Proofs.Registry.PC.Mx (unchanged)
open Direct.LoaderBoundary (AvoidCert)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {q : Kind} {i : Fin 16} {rs : Regs} {m : Ram} {x : View} {j d : Nat}

def Kind.edit : Kind → Addr
  | .rmdir => 0x20487c
  | .unlink => 0x204a03

def deniedMask (i : Fin 16) (m : Ram) (d : Nat) :=
  (notSpec (Resolve.searchBits m d (callerUid i m))).setWidth 8

theorem dilByte (x : View) :
    (Direct.Form.ImmMode.rex 0x40).byte 0xc7 x = x.regs[7].setWidth 8 := rfl

theorem Selected.rmdirAccess (h : Selected .rmdir i rs m j x) (pc : x.pc = 0x204845)
    (hd : d < 256) (word : memLoad m 0x123ff00#64 32 = BitVec.ofNat 32 d) :
    PhysicalJournal.Cert 10 x (fun y => y.pc = 0x204872 ∧
      y.regs[6].setWidth 8 = deniedMask i m d ∧ y.regs[0] = 0xfffffffffffffff3 ∧
      Selected .rmdir i rs m j y) := by
  have readIdx (r : Regs) : r[Kind.rmdir.index] = r[7] := rfl
  have readOff (r : Regs) : r[Kind.rmdir.offsetReg] = r[1] := rfl
  have idx : x.regs[7] = (BitVec.ofNat 32 j).setWidth 64 := h.index
  have off : x.regs[1] = BitVec.ofNat 64 (8296*j) := h.offset
  apply AvoidCert.atPc pc
  jstep (markOther _ _ ip204845 rfl unchanged rfl) with [h.bp,h.ram,word]
  · slot_guard [h.bp]
  jstep (markOther _ _ ip204848 rfl unchanged rfl) with [Open.Mode.scale hd]
  jstep (markOther _ _ ip20484f rfl unchanged rfl) with [Resolve.uidEa]
  · exact ((FsRecovery.Inode.inode hd).sub 20 4 (by decide)).mono fun _ => Workspace.input
  jstep (markOther _ _ ip204855 rfl unchanged rfl) with [Open.Mode.modeEa]
  · exact ((FsRecovery.Inode.inode hd).sub 16 4 (by decide)).mono fun _ => Workspace.input
  jstep (markOther _ _ ip20485b rfl unchanged rfl) with []
  jstep (markOther _ _ ip20485d rfl unchanged rfl) with [Direct.Form.shr32,Direct.Form.ShiftKind.fixed,
    Direct.Form.ShiftKind.result,Direct.Form.shr_bits,Direct.Form.shr_zero_flags]
  jstep (markOther _ _ ip204860 rfl unchanged rfl) with
    [Direct.Form.cmpRegMem32,Direct.DwordCompare.regMem,Direct.DwordCompare.loadFlags,h.bx]
  · exact ProcessRun.proc_input i (off := 700) (n := 4) (by decide)
  jstep (markOther _ _ ip204866 rfl unchanged rfl) with [Direct.PrepMap.cmov32]
  jstep (markOther _ _ ip204869 rfl unchanged rfl) with [Direct.Form.not32,Direct.PrepMap.not32]
  jstep (markOther _ _ ip20486b rfl unchanged rfl) with []
  apply AvoidCert.done
  refine ⟨rfl,?_,by simp,⟨?_,?_,?_,?_,rfl⟩,?_,?_⟩
  · have ne (a b : BitVec 32) : condHolds (5#4) (cmpSpec a b) = !(a == b) := neq_branch a b
    simp [deniedMask,Resolve.searchBits,inoUid,inoMode,callerUid,fieldAddr,ne]
    rfl
  all_goals simp [readIdx,readOff,h.sp,h.bp,h.bx,h.stride,idx,off]

theorem rmdirCheck (pc : x.pc = 0x204872) (bits : x.regs[6].setWidth 8 = deniedMask i m d) :
    PhysicalJournal.Cert 2 x (fun y =>
      y.pc = (if deniedMask i m d &&& 3 = 0 then Kind.rmdir.edit else Kind.rmdir.pc 47) ∧
      y.regs = x.regs ∧ y.ram = x.ram) := by
  apply AvoidCert.atPc pc
  jstep (markOther _ _ ip204872 rfl unchanged rfl) with [Direct.Form.testF6,Resolve.sil_byte,bits]
  refine AvoidCert.jcc32 (markOther _ _ ip204876 rfl unchanged rfl) 0x2047ef 0x20487c
    (by decide +kernel) rfl (by decide) rfl (.done ⟨?_,rfl,rfl⟩)
  simp only [StatusFlags.ofRFLAGS_store,mkdirDeniedBranch,Bool.not_eq_true',beq_eq_false_iff_ne,ite_not]
  rfl

theorem Selected.unlinkAccess (h : Selected .unlink i rs m j x) (pc : x.pc = 0x2049d0)
    (hd : d < 256) (word : memLoad m 0x123ff00#64 32 = BitVec.ofNat 32 d) :
    PhysicalJournal.Cert 10 x (fun y => y.pc = 0x2049fd ∧
      y.regs[7].setWidth 8 = deniedMask i m d ∧ y.regs[0] = 0xfffffffffffffff3 ∧
      Selected .unlink i rs m j y) := by
  have readIdx (r : Regs) : r[Kind.unlink.index] = r[1] := rfl
  have readOff (r : Regs) : r[Kind.unlink.offsetReg] = r[2] := rfl
  have idx : x.regs[1] = (BitVec.ofNat 32 j).setWidth 64 := h.index
  have off : x.regs[2] = BitVec.ofNat 64 (8296*j) := h.offset
  apply AvoidCert.atPc pc
  jstep (markOther _ _ ip2049d0 rfl unchanged rfl) with [h.bp,h.ram,word]
  · slot_guard [h.bp]
  jstep (markOther _ _ ip2049d3 rfl unchanged rfl) with [Open.Mode.scale hd]
  jstep (markOther _ _ ip2049da rfl unchanged rfl) with [Resolve.uidEa]
  · exact ((FsRecovery.Inode.inode hd).sub 20 4 (by decide)).mono fun _ => Workspace.input
  jstep (markOther _ _ ip2049e0 rfl unchanged rfl) with [Open.Mode.modeEa]
  · exact ((FsRecovery.Inode.inode hd).sub 16 4 (by decide)).mono fun _ => Workspace.input
  jstep (markOther _ _ ip2049e6 rfl unchanged rfl) with []
  jstep (markOther _ _ ip2049e8 rfl unchanged rfl) with [Direct.Form.shr32,Direct.Form.ShiftKind.fixed,
    Direct.Form.ShiftKind.result,Direct.Form.shr_bits,Direct.Form.shr_zero_flags]
  jstep (markOther _ _ ip2049eb rfl unchanged rfl) with
    [Direct.Form.cmpRegMem32,Direct.DwordCompare.regMem,Direct.DwordCompare.loadFlags,h.bx]
  · exact ProcessRun.proc_input i (off := 700) (n := 4) (by decide)
  jstep (markOther _ _ ip2049f1 rfl unchanged rfl) with [Direct.PrepMap.cmov32]
  jstep (markOther _ _ ip2049f4 rfl unchanged rfl) with [Direct.Form.not32,Direct.PrepMap.not32]
  jstep (markOther _ _ ip2049f6 rfl unchanged rfl) with []
  apply AvoidCert.done
  refine ⟨rfl,?_,by simp,⟨?_,?_,?_,?_,rfl⟩,?_,?_⟩
  · have ne (a b : BitVec 32) : condHolds (5#4) (cmpSpec a b) = !(a == b) := neq_branch a b
    simp [deniedMask,Resolve.searchBits,inoUid,inoMode,callerUid,fieldAddr,ne]
    rfl
  all_goals simp [readIdx,readOff,h.sp,h.bp,h.bx,h.stride,idx,off]

theorem unlinkCheck (pc : x.pc = 0x2049fd) (bits : x.regs[7].setWidth 8 = deniedMask i m d) :
    PhysicalJournal.Cert 2 x (fun y =>
      y.pc = (if deniedMask i m d &&& 3 = 0 then Kind.unlink.edit else Kind.unlink.pc 47) ∧
      y.regs = x.regs ∧ y.ram = x.ram) := by
  apply AvoidCert.atPc pc
  jstep (markOther _ _ ip2049fd rfl unchanged rfl) with [Direct.Form.testF6,dilByte,bits]
  refine AvoidCert.jcc (markOther _ _ ip204a01 rfl unchanged rfl) 0x20498f 0x204a03
    (by decide +kernel) rfl (by decide) rfl (.done ⟨?_,rfl,rfl⟩)
  simp only [StatusFlags.ofRFLAGS_store,mkdirDeniedBranch,Bool.not_eq_true',beq_eq_false_iff_ne,ite_not]
  rfl

theorem Selected.permission (h : Selected q i rs m j x) (pc : x.pc = q.perm)
    (hd : d < 256) (word : dirWord m = BitVec.ofNat 32 d) :
    PhysicalJournal.Cert (10+2) x (fun y =>
      y.pc = (if deniedMask i m d &&& 3 = 0 then q.edit else q.pc 47) ∧
      y.regs[0] = 0xfffffffffffffff3 ∧ Selected q i rs m j y) := by
  cases q
  case' rmdir =>
    refine (h.rmdirAccess pc hd word).bind (m := 2) ?_
    rintro y ⟨rip,bits,ax,s⟩
    refine (rmdirCheck rip bits).weaken ?_
  case' unlink =>
    refine (h.unlinkAccess pc hd word).bind (m := 2) ?_
    rintro y ⟨rip,bits,ax,s⟩
    refine (unlinkCheck rip bits).weaken ?_
  all_goals
    rintro z ⟨next,regs,ram⟩
    refine ⟨next,?_,⟨?_,?_,?_,?_,ram.trans s.ram⟩,?_,?_⟩
    all_goals rw [regs]
    · exact ax
    · exact s.sp
    · exact s.bp
    · exact s.bx
    · exact s.stride
    · exact s.index
    · exact s.offset

end Kernel.Proofs.Direct.SlotModel.FsRun.Paths.Remove
