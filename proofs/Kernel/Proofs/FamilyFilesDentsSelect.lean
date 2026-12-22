import Kernel.Proofs.FamilyFilesDentsProbe

namespace Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Guarantees
open Direct.LoaderBoundary (AvoidCert)
open Kernel.Proofs.Direct.SlotModel.SysTransition.History (sameMx)
open Kernel.Proofs.Direct.NetRun.Pid (stamp)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {i j : Nat} {x : View}

theorem dentsSentinel (v : BitVec 32) :
    condHolds 4 (cmpSpec v 0xffffffff) = true ↔ v = 0xffffffff := by
  change (cmpSpec v 0xffffffff).ZF = true ↔ _
  simp [cmpSpec_ZF]

theorem DentsCursor.choose (h : DentsCursor j i x) (pc : x.pc = 0x2044bd) :
    ∃ cost, Framed.Proof cost x (DentsProbe j i x.ram 0x20447f 0x2044d6) := by
  by_cases empty : x.regs[15].setWidth 32 = 0xffffffff
  · refine ⟨2,AvoidCert.atPc pc ?_⟩
    slot_avoid_step (stamp _ _ ip2044bd rfl sameMx rfl) with [Direct.PrepCert.Form.cmp32X]
    refine AvoidCert.jcc (stamp _ _ ip2044c1 rfl sameMx rfl) 0x20447f 0x2044c3
      (by decide +kernel) rfl (by decide) rfl ?_
    apply AvoidCert.done
    refine ⟨⟨h.sp,h.bp,h.count,h.ax,h.cx,h.best⟩,rfl,.inl ?_⟩
    simp [StatusFlags.ofRFLAGS_store,empty]
    <;> rfl
  obtain ⟨k,hk,sel⟩ := h.best.resolve_left empty
  refine ⟨6,AvoidCert.atPc pc ?_⟩
  slot_avoid_step (stamp _ _ ip2044bd rfl sameMx rfl) with [Direct.PrepCert.Form.cmp32X]
  refine AvoidCert.jcc (stamp _ _ ip2044c1 rfl sameMx rfl) 0x20447f 0x2044c3
    (by decide +kernel) rfl (by decide) rfl ?_
  split
  case isTrue hit =>
    exfalso
    simp only [StatusFlags.ofRFLAGS_store] at hit
    exact empty ((dentsSentinel _).mp hit)
  slot_avoid_step (stamp _ _ ip2044c3 rfl sameMx rfl) with [Direct.Form.move32X,sel]
  slot_avoid_step (stamp _ _ ip2044c6 rfl sameMx rfl) with
    [Direct.Form.mulImm32,Direct.Form.mul_value,Open.Mode.scale hk]
  slot_avoid_step (stamp _ _ ip2044cd rfl sameMx rfl) with
    [Direct.Form.cmpRegMem64,Direct.Form.memCmp,Direct.PrepMap.Compare.regMem64,
      Direct.FsRecovery.Inode.id_ea]
  · exact (FsRecovery.Inode.first hk).mono fun _ => Workspace.input
  refine AvoidCert.jcc (stamp _ _ ip2044d4 rfl sameMx rfl) 0x20447f 0x2044d6
    (by decide +kernel) rfl (by decide) rfl ?_
  apply AvoidCert.done
  refine ⟨⟨by simpa using h.sp,by simpa using h.bp,by simpa using h.count,by simpa using h.ax,
    by simpa using h.cx,by simpa using h.best⟩,rfl,?_⟩
  split
  · exact .inl rfl
  · exact .inr rfl

theorem DentsCursor.skip (h : DentsCursor j i x) (pc : x.pc = 0x2044d6) :
    Framed.Proof 1 x (fun y => DentsCursor j i y ∧ y.ram = x.ram ∧ y.pc = 0x204490) := by
  apply AvoidCert.atPc pc
  refine AvoidCert.jump (stamp _ _ ip2044d6 rfl sameMx rfl) 0x204490
    (by decide +kernel) (by decide) rfl ?_
  apply AvoidCert.done
  exact ⟨⟨h.sp,h.bp,h.count,h.ax,h.cx,h.best⟩,rfl,rfl⟩

theorem dentsDeltaNext (i : Nat) : dentsDelta i + 8296#64 = dentsDelta (i+1) := by
  unfold dentsDelta
  rw [Nat.mul_add,Nat.mul_one,BitVec.ofNat_add]
  bv_omega

theorem dentsStop (hi : i < 256) : (addSpec (dentsDelta i) 8296).2.ZF = decide (i = 255) := by
  change (dentsDelta i + 8296#64 == 0) = _
  rw [dentsDeltaNext]
  by_cases last : i = 255
  · subst i
    decide
  have ne : dentsDelta (i+1) ≠ 0 := by
    intro zero
    have bound := (KernelObjects.Ramfs.inodeAddr_bounds (by omega : i+1 < 256)).2
    rw [← dentsId,zero] at bound
    exact (by decide : ¬ ((0 : Addr) + 0x4292e0#64).toNat + 8296 ≤ 0x4292e0) bound
  rw [beq_eq_false_iff_ne.mpr ne,decide_eq_false last]

def DentsNext (j i : Nat) (m : Ram) (y : View) :=
  DentsCursor j (i+1) y ∧ y.ram = m ∧ y.pc = if i = 255 then 0x2044e0 else 0x20449a

theorem DentsCursor.advance (h : DentsCursor j i x) (pc : x.pc = 0x204490) (hi : i < 256) :
    Framed.Proof 3 x (DentsNext j i x.ram) := by
  apply AvoidCert.atPc pc
  slot_avoid_step (stamp _ _ ip204490 rfl sameMx rfl) with [Direct.Form.inc32,h.cx,Direct.Form.inc_value]
  slot_avoid_step (stamp _ _ ip204492 rfl sameMx rfl) with [Direct.UserCopy.Leaf.addRax,h.ax]
  refine AvoidCert.jcc (stamp _ _ ip204498 rfl sameMx rfl) 0x2044e0 0x20449a
    (by decide +kernel) rfl (by decide) rfl ?_
  apply AvoidCert.done
  refine ⟨⟨by simpa using h.sp,by simpa using h.bp,by simpa using h.count,?_,?_,
    by simpa using h.best⟩,rfl,?_⟩
  · simpa [Direct.Form.add_value] using dentsDeltaNext i
  · simp [BitVec.ofNat_add]
  · simp only [StatusFlags.ofRFLAGS_store]
    change (if (addSpec (dentsDelta i) 8296).2.ZF then (0x2044e0 : Addr) else 0x20449a) = _
    rw [dentsStop hi]
    simp

end Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles
