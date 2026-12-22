import Kernel.Proofs.FamilyFilesDentsCopySites
import Kernel.Proofs.ShiftFamilyRegs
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

structure DentsCopy (rs : Direct.ProcessRun.Regs) (m : Ram) (n : BitVec 16) (j : Nat)
    (x : View) : Prop where
  pc : x.pc = 0x205b90
  sp : x.regs[4] = 0x123feb8
  bp : x.regs[5] = 0x123ff10
  caller : x.regs[7] = rs[7]
  dest : x.regs[6] = rs[2]
  src : x.regs[2] = 0x629980
  len : x.regs[1] = BitVec.ofNat 64 (72*j)
  r15 : x.regs[15] = BitVec.ofNat 64 (72*j)
  fetch : memLoad x.ram 0x123feb8 64 = 0x2045ba
  base : DentsBase rs m n x.ram

variable {j : Nat} {rs : Direct.ProcessRun.Regs} {m : Ram} {n : BitVec 16} {x y : View}

theorem dentsLength (j : Nat) :
    BitVec.ofNat 64 (8*j) + BitVec.ofNat 64 (8*(8*j)) = BitVec.ofNat 64 (72*j) := by
  rw [← BitVec.ofNat_add,show 8*j+8*(8*j) = 72*j by omega]

theorem DentsCount.copy (h : DentsCount j x) (base : DentsBase rs m n x.ram)
    (pc : x.pc = 0x20459d) : Framed.Proof 7 x (DentsCopy rs m n j) := by
  have bp := h.bp
  have sp := h.sp
  apply AvoidCert.atPc pc
  slot_avoid_step (stamp _ _ ip20459d rfl sameMx rfl) with
    [Direct.Form.shl64,h.count,Direct.Form.shl_bits,ofNat_shl3]
  slot_avoid_step (stamp _ _ ip2045a1 rfl sameMx rfl) with [ofNat_shl3,dentsLength]
  slot_avoid_step (stamp _ _ ip2045a5 rfl sameMx rfl) with []
  slot_avoid_step (stamp _ _ ip2045aa rfl sameMx rfl) with [bp]
  · slot_guard [bp]
  slot_avoid_step (stamp _ _ ip2045ae rfl sameMx rfl) with [bp]
  · slot_guard [bp]
  slot_avoid_step (stamp _ _ ip2045b2 rfl sameMx rfl) with []
  refine AvoidCert.call (stamp _ _ ip2045b5 rfl sameMx rfl) 0x205b90 0x2045ba
    (by decide +kernel) rfl (by decide) rfl ?_ ?_ ?_
  all_goals try direct_normalize
  all_goals try rw [sp]
  · exact stack_ws _ (by decide) (by decide)
  · exact SysTransition.Driver.Framed.LoaderBoundary.protectedConst
      (by decide) (by decide) (by decide) (by decide) (by decide)
  apply AvoidCert.done
  refine ⟨rfl,by simp,by simpa using h.bp,by simpa using base.proc,by simpa using base.saved.dst,
    by simp,by simp,by simp,word64_at _ _ _,base.after ?_⟩
  refine Frame.afterWrite _ _ _ (.refl _) (by decide) ?_
  intro p hp lo hi
  change 0x123feb8 ≤ p.toNat at lo
  change p.toNat < 0x123fec0 at hi
  exact hp.2.1 ⟨by omega,by omega⟩

theorem DentsCopy.transfer (a : DentsCopy rs m n j x) (mt : Matches x y) :
    DentsCopy rs m n j y := by
  refine ⟨mt.pc.trans a.pc,by rw [mt.regs,a.sp],by rw [mt.regs,a.bp],by rw [mt.regs,a.caller],
    by rw [mt.regs,a.dest],by rw [mt.regs,a.src],by rw [mt.regs,a.len],by rw [mt.regs,a.r15],
    ?_,a.base.after (mt.mem.mono fun _ hp => hp.1)⟩
  exact (mt.mem.load (n := 64) ((stack_ws _ (by decide) (by decide)).mono
    fun _ => Workspace.input)).trans a.fetch

end Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles
