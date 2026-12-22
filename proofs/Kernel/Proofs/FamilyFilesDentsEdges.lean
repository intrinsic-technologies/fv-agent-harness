import Kernel.Proofs.FamilyFilesDentsSelect
import Kernel.Proofs.FamilyFilesDentsLimit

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

structure DentsCount (j : Nat) (x : View) : Prop where
  sp : x.regs[4] = 0x123fec0
  bp : x.regs[5] = 0x123ff10
  count : x.regs[7] = BitVec.ofNat 64 j

def DentsChoice (j : Nat) (x : View) : Prop :=
  DentsCount j x ∧ (x.pc = 0x20459d ∨
    (x.pc = 0x2044ea ∧ j < 56 ∧ ∃ i, i < 256 ∧ x.regs[15].setWidth 32 = BitVec.ofNat 32 i))

variable {j : Nat} {x y : View} {rs : Direct.ProcessRun.Regs} {m : Ram} {n : BitVec 16}

theorem DentsCount.transfer (h : DentsCount j x) (mt : Matches x y) : DentsCount j y :=
  ⟨by rw [mt.regs,h.sp],by rw [mt.regs,h.bp],by rw [mt.regs,h.count]⟩

theorem DentsChoice.transfer (h : DentsChoice j x) (mt : Matches x y) : DentsChoice j y := by
  refine ⟨h.1.transfer mt,?_⟩
  rw [mt.pc,mt.regs]
  exact h.2

theorem DentsLoop.check (h : DentsLoop rs m n j x) :
    Framed.Proof 2 x (fun y => DentsCount j y ∧ y.ram = x.ram ∧
      (y.pc = 0x20459d ∨ (y.pc = 0x20446b ∧ j < 56))) := by
  have bp := h.bp
  apply AvoidCert.atPc h.pc
  slot_avoid_step (stamp _ _ ip204461 rfl sameMx rfl) with
    [Direct.Form.cmpRegMem64,Direct.Form.memCmp,Direct.PrepMap.Compare.regMem64,bp]
  · slot_guard [bp]
  refine AvoidCert.jcc32 (stamp _ _ ip204465 rfl sameMx rfl) 0x20459d 0x20446b
    (by decide +kernel) rfl (by decide) rfl ?_
  apply AvoidCert.done
  refine ⟨⟨h.sp,h.bp,h.count⟩,rfl,?_⟩
  split
  · exact .inl rfl
  case isFalse room =>
    refine .inr ⟨rfl,?_⟩
    simp only [StatusFlags.ofRFLAGS_store,Direct.PrepParams.cmp_jae,decide_eq_true_eq] at room
    have bound := h.bounded
    have limit := h.base.limit
    have small : x.regs[7].toNat = j := by rw [h.count,addr_nat (by omega)]
    change ¬ (memLoad x.ram 0x123fec8 64).toNat ≤ x.regs[7].toNat at room
    omega

theorem DentsCount.begin (h : DentsCount j x) (pc : x.pc = 0x20446b) :
    Framed.Proof 4 x (fun y => DentsCursor j 1 y ∧ y.ram = x.ram ∧ y.pc = 0x20449a) := by
  apply AvoidCert.atPc pc
  slot_avoid_step (stamp _ _ ip20446b rfl sameMx rfl) with [Direct.Form.imm32X,Direct.Form.assign]
  slot_avoid_step (stamp _ _ ip204471 rfl sameMx rfl) with []
  slot_avoid_step (stamp _ _ ip204478 rfl sameMx rfl) with []
  refine AvoidCert.jump (stamp _ _ ip20447d rfl sameMx rfl) 0x20449a
    (by decide +kernel) (by decide) rfl ?_
  apply AvoidCert.done
  refine ⟨⟨by simpa using h.sp,by simpa using h.bp,by simpa using h.count,?_,?_,.inl ?_⟩,rfl,rfl⟩
  · simp [dentsDelta]
  · simp
  · simp

theorem DentsCursor.exit (h : DentsCursor j 256 x) (pc : x.pc = 0x2044e0) (room : j < 56) :
    ∃ cost, Framed.Proof cost x (fun y => DentsChoice j y ∧ y.ram = x.ram) := by
  by_cases empty : x.regs[15].setWidth 32 = 0xffffffff
  · refine ⟨4,AvoidCert.atPc pc ?_⟩
    slot_avoid_step (stamp _ _ ip2044e0 rfl sameMx rfl) with [Direct.PrepCert.Form.cmp32X]
    refine AvoidCert.jcc32 (stamp _ _ ip2044e4 rfl sameMx rfl) 0x204457 0x2044ea
      (by decide +kernel) rfl (by decide) rfl ?_
    split
    case isFalse miss =>
      simp only [StatusFlags.ofRFLAGS_store] at miss
      exact False.elim (miss ((dentsSentinel _).mpr empty))
    slot_avoid_step (stamp _ _ ip204457 rfl sameMx rfl) with [Direct.PrepCert.Form.cmp32X]
    refine AvoidCert.jcc32 (stamp _ _ ip20445b rfl sameMx rfl) 0x20459d 0x204461
      (by decide +kernel) rfl (by decide) rfl ?_
    apply AvoidCert.done
    refine ⟨⟨⟨h.sp,h.bp,h.count⟩,.inl ?_⟩,rfl⟩
    simp [StatusFlags.ofRFLAGS_store,empty] <;> rfl
  refine ⟨2,AvoidCert.atPc pc ?_⟩
  slot_avoid_step (stamp _ _ ip2044e0 rfl sameMx rfl) with [Direct.PrepCert.Form.cmp32X]
  refine AvoidCert.jcc32 (stamp _ _ ip2044e4 rfl sameMx rfl) 0x204457 0x2044ea
    (by decide +kernel) rfl (by decide) rfl ?_
  split
  case isTrue hit =>
    simp only [StatusFlags.ofRFLAGS_store] at hit
    exact False.elim (empty ((dentsSentinel _).mp hit))
  apply AvoidCert.done
  exact ⟨⟨⟨h.sp,h.bp,h.count⟩,.inr ⟨rfl,room,h.best.resolve_left empty⟩⟩,rfl⟩

end Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles
