import Kernel.Proofs.FamilyFilesDentsEmitSites
import Kernel.Proofs.KernelObjects.Ramfs.Addresses
import Kernel.Proofs.FamilyFilesDentsLoop

namespace Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Guarantees
open Direct.LoaderBoundary (AvoidCert)
open Kernel.Proofs.KernelObjects.Ramfs (ofNat_shl3)
open Kernel.Proofs.Direct.SlotModel.SysTransition.History (sameMx)
open Kernel.Proofs.Direct.NetRun.Pid (stamp)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

def dentsAddr (j : Nat) := BitVec.ofNat 64 (0x629980 + 72 * j)

theorem dentsStride (j : Nat) :
    (BitVec.ofNat 64 (8*j) <<< 3) + BitVec.ofNat 64 (8*j) = BitVec.ofNat 64 (72*j) := by
  rw [ofNat_shl3,← BitVec.ofNat_add,show 8*(8*j)+8*j = 72*j by omega]

theorem dentsDest (j : Nat) :
    (BitVec.ofNat 64 (8*j) <<< 3) + 0x629980#64 + BitVec.ofNat 64 (8*j) = dentsAddr j := by
  rw [BitVec.add_comm _ 0x629980#64,BitVec.add_assoc,dentsStride]
  unfold dentsAddr
  rw [BitVec.ofNat_add]

structure DentsFill (j i : Nat) (r : Ram) (x : View) : Prop where
  fill : SlotModel.Fill.Caller 0x123feb0 0x204518 (dentsAddr j) 72 x
  bp : x.regs[5] = 0x123ff10
  bx : x.regs[3] = BitVec.ofNat 64 (72*j)
  scale : x.regs[13] = BitVec.ofNat 64 (8*j)
  idx : x.regs[15].setWidth 32 = BitVec.ofNat 32 i
  saved : memLoad x.ram 0x123fec0 64 = BitVec.ofNat 64 j
  frame : Frame dentsHold r x.ram

variable {j i : Nat} {x y : View} {r : Ram}

theorem dentsAddrNat (room : j < 56) : (dentsAddr j).toNat = 0x629980 + 72*j :=
  addr_nat (by omega)

theorem DentsCount.call (a : DentsCount j x) (pc : x.pc = 0x2044ea)
    (room : j < 56) (idx : x.regs[15].setWidth 32 = BitVec.ofNat 32 i) :
    Framed.Proof 9 x (DentsFill j i x.ram) := by
  have sp := a.sp
  have bp := a.bp
  apply AvoidCert.atPc pc
  slot_avoid_step (stamp _ _ ip2044ea rfl sameMx rfl) with [bp,a.count]
  · slot_guard [bp]
  · exact SysTransition.Driver.Framed.LoaderBoundary.protectedConst
      (by decide) (by decide) (by decide) (by decide) (by decide)
  slot_avoid_step (stamp _ _ ip2044ee rfl sameMx rfl) with [a.count,ofNat_shl3]
  slot_avoid_step (stamp _ _ ip2044f6 rfl sameMx rfl) with []
  slot_avoid_step (stamp _ _ ip2044fe rfl sameMx rfl) with [dentsStride]
  slot_avoid_step (stamp _ _ ip204501 rfl sameMx rfl) with []
  slot_avoid_step (stamp _ _ ip204509 rfl sameMx rfl) with [dentsDest]
  slot_avoid_step (stamp _ _ ip20450c rfl sameMx rfl) with []
  slot_avoid_step (stamp _ _ ip204511 rfl sameMx rfl) with []
  refine AvoidCert.call (stamp _ _ ip204513 rfl sameMx rfl) 0x206ef0 0x204518
    (by decide +kernel) rfl (by decide) rfl ?_ ?_ ?_
  all_goals try direct_normalize
  all_goals try rw [sp]
  · exact stack_ws _ (by decide) (by decide)
  · exact SysTransition.Driver.Framed.LoaderBoundary.protectedConst
      (by decide) (by decide) (by decide) (by decide) (by decide)
  apply AvoidCert.done
  have dst := dentsAddrNat room
  refine ⟨⟨rfl,by simp,?_,by simp [bump],?_,?_,?_,by decide,word64_at _ _ _⟩,
    by simpa using a.bp,?_,?_,by simpa using idx,?_,?_⟩
  · first | (simp; done) | simp [dentsDest]
  · intro _
    exact ⟨by omega,by omega,fun _ _ _ => .inl ⟨by omega,by omega⟩⟩
  · slot_guard []
  · intro _
    unfold Separate
    simp only [BitVec.reduceToNat]
    omega
  · first | (simp; done) | simp [dentsStride]
  · first | (simp; done) | simp [ofNat_shl3]
  · exact (read_past _ _ _ _ _ (by decide)).trans (word64_at _ _ _)
  · refine Frame.afterWrite _ _ _ (Frame.afterWrite _ _ _ (.refl _) (by decide) ?_) (by decide) ?_
    all_goals
      intro p hp lo hi
      apply hp.2.1
      unfold Window
      first
      | change 0x123feb8 ≤ p.toNat at lo
        change p.toNat < 0x123fec0 at hi
      | change 0x123fec0 ≤ p.toNat at lo
        change p.toNat < 0x123fec8 at hi
      omega

theorem DentsFill.transfer (a : DentsFill j i r x) (mt : Matches x y) :
    DentsFill j i r y := by
  have c := a.fill
  refine ⟨⟨mt.pc.trans c.pc,by rw [mt.regs,c.sp],by rw [mt.regs,c.arg],by rw [mt.regs,c.len],
    c.area,c.stack,c.disjoint,c.target,?_⟩,by rw [mt.regs,a.bp],by rw [mt.regs,a.bx],
    by rw [mt.regs,a.scale],by rw [mt.regs,a.idx],?_,a.frame.trans (mt.mem.mono fun _ hp => hp.1)⟩
  · exact (mt.mem.load (n := 64) ((stack_ws _ (by decide) (by decide)).mono
      fun _ => Workspace.input)).trans c.fetch
  · exact (mt.mem.load (n := 64) ((stack_ws _ (by decide) (by decide)).mono
      fun _ => Workspace.input)).trans a.saved

end Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles
