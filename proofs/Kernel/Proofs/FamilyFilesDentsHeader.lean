import Kernel.Proofs.FamilyFilesDentsFill
import Kernel.Proofs.FamilyFilesDentsBuffer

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

structure DentsData (j : Nat) (r s : Ram) : Prop where
  saved : memLoad s 0x123fec0 64 = BitVec.ofNat 64 j
  frame : Frame dentsHold r s

structure DentsLine (j i : Nat) (r : Ram) (x : View) : Prop where
  sp : x.regs[4] = 0x123fec0
  bp : x.regs[5] = 0x123ff10
  bx : x.regs[3] = BitVec.ofNat 64 (72*j)
  ax : x.regs[0] = BitVec.ofNat 64 (8296*i)
  idx : x.regs[15].setWidth 32 = BitVec.ofNat 32 i
  data : DentsData j r x.ram

structure DentsName (j i t : Nat) (r : Ram) (x : View) : Prop extends DentsLine j i r x where
  cx : x.regs[1] = BitVec.ofNat 64 t

variable {i j t : Nat} {r s m : Ram} {x y : View}

theorem DentsData.after (h : DentsData j r s) (fr : Frame dentsBufferKeep s m) :
    DentsData j r m :=
  ⟨(dentsBufferSaved fr).trans h.saved,h.frame.trans (fr.mono fun _ hp => ⟨hp.1,hp.2.2⟩)⟩

theorem DentsLine.transfer (h : DentsLine j i r x) (mt : Matches x y) : DentsLine j i r y :=
  ⟨by rw [mt.regs,h.sp],by rw [mt.regs,h.bp],by rw [mt.regs,h.bx],by rw [mt.regs,h.ax],
    by rw [mt.regs,h.idx],h.data.after (mt.mem.mono fun _ hp => hp.1)⟩

theorem DentsName.transfer (h : DentsName j i t r x) (mt : Matches x y) : DentsName j i t r y :=
  ⟨h.toDentsLine.transfer mt,by rw [mt.regs,h.cx]⟩

theorem DentsCleared.fields (h : DentsCleared j i r x) (room : j < 56) (hi : i < 256) :
    Framed.Proof 6 x (fun y => DentsLine j i r y ∧ y.regs[13] = BitVec.ofNat 64 (8*j) ∧
      y.pc = 0x204542) := by
  have id := DentsRange.header (c := 0x629980) (len := 8) room (by decide) (by decide)
  have len := DentsRange.header (c := 0x629988) (len := 2) room (by decide) (by decide)
  apply AvoidCert.atPc h.pc
  slot_avoid_step (stamp _ _ ip204518 rfl sameMx rfl) with [Direct.Form.move32X,h.idx]
  slot_avoid_step (stamp _ _ ip20451b rfl sameMx rfl) with
    [Direct.Form.mulImm32,Direct.Form.mul_value,Open.Mode.scale hi]
  slot_avoid_step (stamp _ _ ip204522 rfl sameMx rfl) with [Direct.FsRecovery.Inode.id_ea]
  · exact (FsRecovery.Inode.first hi).mono fun _ => Workspace.input
  slot_avoid_step (stamp _ _ ip204529 rfl sameMx rfl) with [h.scale]
  · exact id.area
  · exact id.protected _
  slot_avoid_step (stamp _ _ ip204531 rfl sameMx rfl) with [FsRecovery.Close.storeImm16X,h.scale]
  · exact len.area
  · exact len.protected _
  slot_avoid_step (stamp _ _ ip20453c rfl sameMx rfl) with [Open.Mode.modeEa]
  · exact ((FsRecovery.Inode.inode hi).sub 16 4 (by decide)).mono fun _ => Workspace.input
  apply AvoidCert.done
  have data : DentsData j r x.ram := ⟨h.saved,h.frame⟩
  refine ⟨⟨by simpa using h.sp,by simpa using h.bp,by simpa using h.bx,
    by simp,by simpa using h.idx,?_⟩,by simpa using h.scale,rfl⟩
  exact data.after (len.store _ (id.store _ (.refl _)))

theorem DentsLine.fileType (h : DentsLine j i r x) (scale : x.regs[13] = BitVec.ofNat 64 (8*j))
    (pc : x.pc = 0x204542) (room : j < 56) :
    Framed.Proof 9 x (fun y => DentsName j i 0 r y ∧ y.pc = 0x204570) := by
  have ty := DentsRange.header (c := 0x62998a) (len := 1) room (by decide) (by decide)
  apply AvoidCert.atPc pc
  slot_avoid_step (stamp _ _ ip204542 rfl sameMx rfl) with []
  slot_avoid_step (stamp _ _ ip204547 rfl sameMx rfl) with [Direct.IngressFilter.and32]
  slot_avoid_step (stamp _ _ ip204549 rfl sameMx rfl) with [Direct.PrepMap.cmpImm32]
  slot_avoid_step (stamp _ _ ip20454f rfl sameMx rfl) with
    [Direct.Form.setByte,Direct.PrepCert.Form.setByte,Direct.PrepParams.byteWrite]
  slot_avoid_step (stamp _ _ ip204552 rfl sameMx rfl) with
    [Direct.Form.shl8,Direct.PrepParams.byteAlu]
  slot_avoid_step (stamp _ _ ip204555 rfl sameMx rfl) with
    [Direct.PrepCert.Form.addByte,Direct.PrepParams.byteAlu]
  slot_avoid_step (stamp _ _ ip204558 rfl sameMx rfl) with [SlotModel.Form.store8X,scale]
  · exact ty.area
  · exact ty.protected _
  slot_avoid_step (stamp _ _ ip204560 rfl sameMx rfl) with []
  slot_avoid_step (stamp _ _ ip204562 rfl sameMx rfl) with [Direct.Form.nop]
  apply AvoidCert.done
  refine ⟨⟨⟨by simpa using h.sp,by simpa using h.bp,by simpa using h.bx,
    by simpa using h.ax,by simpa using h.idx,?_⟩,by simp⟩,rfl⟩
  exact h.data.after (ty.store _ (.refl _))

theorem DentsCleared.header (h : DentsCleared j i r x) (room : j < 56) (hi : i < 256) :
    Framed.Proof 15 x (fun y => DentsName j i 0 r y ∧ y.pc = 0x204570) := by
  apply AvoidCert.bind (k := 9) (h.fields room hi)
  rintro _ ⟨line,scale,pc⟩
  exact line.fileType scale pc room

end Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles
