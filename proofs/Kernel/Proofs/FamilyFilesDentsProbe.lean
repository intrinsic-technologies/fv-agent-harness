import Kernel.Proofs.FamilyFilesDentsScanSites
import Kernel.Proofs.FamilyFilesChmodFramed
import Kernel.Proofs.FamilyPathsResolveLookup

namespace Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Guarantees
open Direct.LoaderBoundary (AvoidCert)
open Kernel.Proofs.KernelObjects.Ramfs (inodeAddr)
open Kernel.Proofs.Direct.SlotModel.SysTransition.History (sameMx)
open Kernel.Proofs.Direct.NetRun.Pid (stamp)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

def dentsDelta (i : Nat) : Addr := BitVec.ofNat 64 (8296*i) - 0x206800#64

theorem dentsId (i : Nat) : dentsDelta i + 0x4292e0#64 = inodeAddr i := by
  rw [← Direct.FsRecovery.Inode.id_ea]
  unfold dentsDelta
  bv_omega

theorem dentsLinks (i : Nat) : dentsDelta i + 0x4292fc#64 = inodeAddr i + 28#64 := by
  rw [← dentsId]
  bv_omega

theorem dentsParent (i : Nat) : dentsDelta i + 0x4292f8#64 = inodeAddr i + 24#64 := by
  rw [← dentsId]
  bv_omega

def DentsCandidate (v : Addr) : Prop :=
  v.setWidth 32 = 0xffffffff ∨ ∃ k, k < 256 ∧ v.setWidth 32 = BitVec.ofNat 32 k

structure DentsCursor (j i : Nat) (x : View) : Prop where
  sp : x.regs[4] = 0x123fec0
  bp : x.regs[5] = 0x123ff10
  count : x.regs[7] = BitVec.ofNat 64 j
  ax : x.regs[0] = dentsDelta i
  cx : x.regs[1].setWidth 32 = BitVec.ofNat 32 i
  best : DentsCandidate x.regs[15]

def DentsProbe (j i : Nat) (m : Ram) (a b : Addr) (x : View) :=
  DentsCursor j i x ∧ x.ram = m ∧ (x.pc = a ∨ x.pc = b)

variable {i j : Nat} {x y : View}

theorem DentsCursor.transfer (h : DentsCursor j i x) (mt : Matches x y) :
    DentsCursor j i y := by
  exact ⟨by rw [mt.regs,h.sp],by rw [mt.regs,h.bp],by rw [mt.regs,h.count],
    by rw [mt.regs,h.ax],by rw [mt.regs,h.cx],by rw [mt.regs]; exact h.best⟩

theorem DentsCursor.id (h : DentsCursor j i x) (pc : x.pc = 0x20449a) (hi : i < 256) :
    Framed.Proof 3 x (DentsProbe j i x.ram 0x204490 0x2044a6) := by
  apply AvoidCert.atPc pc
  slot_avoid_step (stamp _ _ ip20449a rfl sameMx rfl) with [h.ax,dentsId]
  · exact (FsRecovery.Inode.first hi).mono fun _ => Workspace.input
  slot_avoid_step (stamp _ _ ip2044a1 rfl sameMx rfl) with []
  refine AvoidCert.jcc (stamp _ _ ip2044a4 rfl sameMx rfl) 0x204490 0x2044a6
    (by decide +kernel) rfl (by decide) rfl ?_
  apply AvoidCert.done
  refine ⟨⟨by simpa using h.sp,by simpa using h.bp,by simpa using h.count,by simpa using h.ax,
    by simpa using h.cx,by simpa using h.best⟩,rfl,?_⟩
  split
  · exact .inl rfl
  · exact .inr rfl

theorem DentsCursor.links (h : DentsCursor j i x) (pc : x.pc = 0x2044a6) (hi : i < 256) :
    Framed.Proof 2 x (DentsProbe j i x.ram 0x204490 0x2044af) := by
  apply AvoidCert.atPc pc
  slot_avoid_step (stamp _ _ ip2044a6 rfl sameMx rfl) with [Direct.ProcessRun.cmpDword,h.ax,dentsLinks]
  · exact ((FsRecovery.Inode.inode hi).sub 28 4 (by decide)).mono fun _ => Workspace.input
  refine AvoidCert.jcc (stamp _ _ ip2044ad rfl sameMx rfl) 0x204490 0x2044af
    (by decide +kernel) rfl (by decide) rfl ?_
  apply AvoidCert.done
  refine ⟨⟨h.sp,h.bp,h.count,h.ax,h.cx,h.best⟩,rfl,?_⟩
  split
  · exact .inl rfl
  · exact .inr rfl

theorem DentsCursor.parent (h : DentsCursor j i x) (pc : x.pc = 0x2044af) (hi : i < 256) :
    Framed.Proof 2 x (DentsProbe j i x.ram 0x204490 0x2044b8) := by
  apply AvoidCert.atPc pc
  slot_avoid_step (stamp _ _ ip2044af rfl sameMx rfl) with
    [Direct.DwordCompare.memRegX,Direct.DwordCompare.loadFlags,h.ax,dentsParent]
  · exact ((FsRecovery.Inode.inode hi).sub 24 4 (by decide)).mono fun _ => Workspace.input
  refine AvoidCert.jcc (stamp _ _ ip2044b6 rfl sameMx rfl) 0x204490 0x2044b8
    (by decide +kernel) rfl (by decide) rfl ?_
  apply AvoidCert.done
  refine ⟨⟨h.sp,h.bp,h.count,h.ax,h.cx,h.best⟩,rfl,?_⟩
  split
  · exact .inl rfl
  · exact .inr rfl

theorem DentsCursor.offset (h : DentsCursor j i x) (pc : x.pc = 0x2044b8) :
    Framed.Proof 2 x (DentsProbe j i x.ram 0x204490 0x2044bd) := by
  apply AvoidCert.atPc pc
  slot_avoid_step (stamp _ _ ip2044b8 rfl sameMx rfl) with []
  refine AvoidCert.jcc (stamp _ _ ip2044bb rfl sameMx rfl) 0x204490 0x2044bd
    (by decide +kernel) rfl (by decide) rfl ?_
  apply AvoidCert.done
  refine ⟨⟨h.sp,h.bp,h.count,h.ax,h.cx,h.best⟩,rfl,?_⟩
  split
  · exact .inl rfl
  · exact .inr rfl

theorem DentsCursor.take (h : DentsCursor j i x) (pc : x.pc = 0x20447f) (hi : i < 256) :
    Framed.Proof 2 x (fun y => DentsCursor j i y ∧ y.ram = x.ram ∧ y.pc = 0x204490) := by
  apply AvoidCert.atPc pc
  slot_avoid_step (stamp _ _ ip20447f rfl sameMx rfl) with [Direct.Form.move32X,h.cx]
  slot_avoid_step (stamp _ _ ip204482 rfl sameMx rfl) with [Direct.Form.nop]
  apply AvoidCert.done
  refine ⟨⟨by simpa using h.sp,by simpa using h.bp,by simpa using h.count,by simpa using h.ax,
    by simpa using h.cx,.inr ⟨i,hi,?_⟩⟩,rfl,rfl⟩
  simp

end Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles
