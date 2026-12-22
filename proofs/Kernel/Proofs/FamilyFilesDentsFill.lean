import Kernel.Proofs.FamilyFilesDentsEmit
import Kernel.Proofs.FamilyFilesFstatFill
import Kernel.Proofs.SysTransitionFillSlot

namespace Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Guarantees
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {j i : Nat} {x y z : View} {r : Ram}

structure DentsCleared (j i : Nat) (r : Ram) (x : View) : Prop where
  pc : x.pc = 0x204518
  sp : x.regs[4] = 0x123fec0
  bp : x.regs[5] = 0x123ff10
  bx : x.regs[3] = BitVec.ofNat 64 (72*j)
  scale : x.regs[13] = BitVec.ofNat 64 (8*j)
  idx : x.regs[15].setWidth 32 = BitVec.ofNat 32 i
  saved : memLoad x.ram 0x123fec0 64 = BitVec.ofNat 64 j
  frame : Frame dentsHold r x.ram

theorem DentsFill.cleared (a : DentsFill j i r x) (room : j < 56)
    (post : Direct.Fill.Post 0x123feb0 0x204518 (dentsAddr j) 72 x y)
    (mt : Matches y z) : DentsCleared j i r z := by
  have keep : KeepsRegs [0,1,4] x.regs z.regs := by rw [mt.regs]; exact post.regs
  have dst := dentsAddrNat room
  refine ⟨mt.pc.trans post.pc,by rw [mt.regs,post.sp]; rfl,
    (keep 5 (by decide) (by decide)).trans a.bp,(keep 3 (by decide) (by decide)).trans a.bx,
    (keep 13 (by decide) (by decide)).trans a.scale,
    by rw [keep 15 (by decide) (by decide),a.idx],?_,
    (a.frame.trans (post.frame.mono ?_)).trans (mt.mem.mono fun _ hp => hp.1)⟩
  · refine (mt.mem.load (n := 64) ((stack_ws _ (by decide) (by decide)).mono
      fun _ => Workspace.input)).trans ((post.frame.load ?_).trans a.saved)
    refine ⟨by decide,by decide,fun p lo hi => ?_⟩
    unfold Direct.Fill.outside Direct.Fill.away Window
    simp only [BitVec.reduceToNat] at lo hi ⊢
    omega
  · rintro p ⟨_,stack,buf⟩
    unfold Direct.Fill.outside Direct.Fill.away Window
    unfold Window at stack buf
    simp only [BitVec.reduceToNat]
    omega

end Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles
