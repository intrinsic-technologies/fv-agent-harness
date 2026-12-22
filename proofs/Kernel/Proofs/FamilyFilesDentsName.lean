import Kernel.Proofs.FamilyFilesDentsHeader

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

variable {i j t : Nat} {x : View} {r m : Ram} {rs : Direct.ProcessRun.Regs} {n : BitVec 16}

theorem dentsNameEa (i t : Nat) :
    BitVec.ofNat 64 (8296*i) + BitVec.ofNat 64 t + 0x222b08#64 =
      inodeAddr i + BitVec.ofNat 64 (40+t) := by
  rw [← Direct.FsRecovery.Inode.id_ea,BitVec.ofNat_add]
  bv_omega

theorem DentsName.read (h : DentsName j i t r x) (pc : x.pc = 0x204570)
    (hi : i < 256) (limit : t < 60) :
    Framed.Proof 3 x (fun y => DentsName j i t r y ∧ (y.pc = 0x204450 ∨ y.pc = 0x204580)) := by
  apply AvoidCert.atPc pc
  slot_avoid_step (stamp _ _ ip204570 rfl sameMx rfl) with [Direct.Form.read8,h.ax,h.cx,dentsNameEa]
  · exact ((FsRecovery.Inode.inode hi).sub (40+t) 1 (by omega)).mono fun _ => Workspace.input
  slot_avoid_step (stamp _ _ ip204578 rfl sameMx rfl) with [Direct.Form.test8]
  refine AvoidCert.jcc32 (stamp _ _ ip20457a rfl sameMx rfl) 0x204450 0x204580
    (by decide +kernel) rfl (by decide) rfl ?_
  apply AvoidCert.done
  refine ⟨⟨⟨by simpa using h.sp,by simpa using h.bp,by simpa using h.bx,by simpa using h.ax,
    by simpa using h.idx,h.data⟩,by simpa using h.cx⟩,?_⟩
  split
  · exact .inl rfl
  · exact .inr rfl

theorem DentsName.append (h : DentsName j i t r x) (pc : x.pc = 0x204580)
    (room : j < 56) (limit : t < 60) :
    Framed.Proof 4 x (fun y => DentsName j i (t+1) r y ∧
      (y.pc = 0x204590 ∨ (y.pc = 0x204570 ∧ t+1 < 60))) := by
  have byte := DentsRange.name room limit
  apply AvoidCert.atPc pc
  slot_avoid_step (stamp _ _ ip204580 rfl sameMx rfl) with [SlotModel.Form.store8,h.bx,h.cx]
  · exact byte.area
  · exact byte.protected _
  slot_avoid_step (stamp _ _ ip204587 rfl sameMx rfl) with [h.cx]
  slot_avoid_step (stamp _ _ ip20458a rfl sameMx rfl) with []
  refine AvoidCert.jcc (stamp _ _ ip20458e rfl sameMx rfl) 0x204570 0x204590
    (by decide +kernel) rfl (by decide) rfl ?_
  apply AvoidCert.done
  refine ⟨⟨⟨by simpa using h.sp,by simpa using h.bp,by simpa using h.bx,by simpa using h.ax,
    by simpa using h.idx,h.data.after (byte.store _ (.refl _))⟩,?_⟩,?_⟩
  · simp [BitVec.ofNat_add]
  split
  case isTrue next =>
    refine .inr ⟨rfl,?_⟩
    by_cases last : t+1 < 60
    · exact last
    have eq : t = 59 := by omega
    subst t
    simp only [StatusFlags.ofRFLAGS_store] at next
    exact False.elim ((by decide : ¬ condHolds 5 (cmpSpec (60#64) 60) = true) next)
  exact .inl rfl

theorem DentsLine.full (h : DentsLine j i r x) (pc : x.pc = 0x204590) :
    Framed.Proof 1 x (fun y => DentsLine j i r y ∧ y.pc = 0x204450) := by
  apply AvoidCert.atPc pc
  refine AvoidCert.jump (stamp _ _ ip204590 rfl sameMx rfl) 0x204450
    (by decide +kernel) (by decide) rfl ?_
  apply AvoidCert.done
  exact ⟨⟨h.sp,h.bp,h.bx,h.ax,h.idx,h.data⟩,rfl⟩

theorem DentsLine.advance (h : DentsLine j i r x) (pc : x.pc = 0x204450)
    (base : DentsBase rs m n r) (room : j < 56) (hi : i < 256) :
    Framed.Proof 4 x (DentsLoop rs m n (j+1)) := by
  have bp := h.bp
  apply AvoidCert.atPc pc
  slot_avoid_step (stamp _ _ ip204450 rfl sameMx rfl) with [bp,h.data.saved]
  · slot_guard [bp]
  slot_avoid_step (stamp _ _ ip204454 rfl sameMx rfl) with [h.data.saved]
  slot_avoid_step (stamp _ _ ip204457 rfl sameMx rfl) with [Direct.PrepCert.Form.cmp32X,h.idx]
  refine AvoidCert.jcc32 (stamp _ _ ip20445b rfl sameMx rfl) 0x20459d 0x204461
    (by decide +kernel) rfl (by decide) rfl ?_
  split
  case isTrue hit =>
    simp only [StatusFlags.ofRFLAGS_store] at hit
    have eq := (dentsSentinel (BitVec.ofNat 32 i)).mp hit
    have bad := congrArg BitVec.toNat eq
    simp only [BitVec.toNat_ofNat,BitVec.reduceToNat] at bad
    omega
  apply AvoidCert.done
  exact ⟨rfl,by simpa using h.sp,by simpa using h.bp,by simp [BitVec.ofNat_add]; exact h.data.saved,
    room,base.after h.data.frame⟩

end Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles
