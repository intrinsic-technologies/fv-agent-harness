import Kernel.Proofs.FamilyPathsMkdirSlots
import Kernel.Proofs.HighCopySlotFill

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Paths
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Proofs.KernelObjects.Ramfs (inodeAddr inoId inodeAddr_bounds)
open Kernel.Proofs.Registry.PC.Mx (mark unchanged)
open Direct.LoaderBoundary (AvoidCert)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {m : Ram} {x y z : View} {i : Nat}

structure MkdirFill (m : Ram) (i : Nat) (x : View) : Prop where
  fill : SlotModel.Fill.Caller 0x123feb0 0x20470d (inodeAddr i) 8296 x
  value : Direct.Fill.value x = 0
  bp : x.regs[5] = 0x123ff10
  bx : x.regs[3] = BitVec.ofNat 64 (8296*i)
  name : x.regs[12] = Resolve.nameField i
  idx : x.regs[13] = bump i
  inode : x.regs[14] = inodeAddr i
  id : x.regs[15] = 0
  ram : x.ram = memStore m 0x123feb8 0x20470d#64

theorem MkdirTested.clearCall (h : MkdirTested m i x) (pc : x.pc = 0x2046f7)
    (hi : i < 256) (vacant : inoId m i = 0) :
    Registry.PC.Journal.Cert 5 x (MkdirFill m i) := by
  have bounds := inodeAddr_bounds hi
  apply AvoidCert.atPc pc
  jstep (mark _ _ ip2046f7 rfl unchanged) with [h.bx,scanBase,h.ram]
  jstep (mark _ _ ip2046fe rfl unchanged) with []
  jstep (mark _ _ ip204703 rfl unchanged) with []
  jstep (mark _ _ ip204706 rfl unchanged) with []
  refine AvoidCert.call (mark _ _ ip204708 rfl unchanged) 0x206ef0 0x20470d
    (by decide +kernel) rfl (by decide) rfl ?_ ?_ ?_
  all_goals direct_regs [h.sp]
  · slot_guard []
  · refine Registry.PC.Journal.above ?_ ?_ <;> simp only [BitVec.reduceToNat] <;> omega
  apply AvoidCert.done
  refine ⟨⟨rfl,?_,?_,?_,?_,?_,?_,by decide,?_⟩,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simp
  · simp
  · simp [bump]
  · intro _
    exact ⟨by omega,by omega,fun _ _ _ => .inl ⟨by omega,by omega⟩⟩
  · slot_guard []
  · intro _
    unfold Separate
    simp only [BitVec.reduceToNat]
    omega
  · exact word64_at _ _ _
  · simp [Direct.Fill.value] <;> rfl
  all_goals simp [h.bp,h.bx,h.name,h.idx,h.id,vacant]

theorem MkdirFill.actual (h : MkdirFill m i x) (mt : Matches x y) :
    SlotModel.Fill.Caller 0x123feb0 0x20470d (inodeAddr i) 8296 y := by
  have c := h.fill
  refine ⟨mt.pc.trans c.pc,by rw [mt.regs,c.sp],by rw [mt.regs,c.arg],by rw [mt.regs,c.len],
    c.area,c.stack,c.disjoint,c.target,?_⟩
  refine (mt.mem.load (n := 64) ?_).trans c.fetch
  slot_guard []

def clearOutside (i : Nat) (p : Addr) : Prop :=
  Inputs p ∧ ¬ Window 0x123feb0 16 p ∧ ¬ Window (inodeAddr i).toNat 8296 p

structure MkdirCleared (m : Ram) (i : Nat) (z : View) : Prop where
  pc : z.pc = 0x20470d
  sp : z.regs[4] = 0x123fec0
  bp : z.regs[5] = 0x123ff10
  bx : z.regs[3] = BitVec.ofNat 64 (8296*i)
  name : z.regs[12] = Resolve.nameField i
  idx : z.regs[13] = bump i
  inode : z.regs[14] = inodeAddr i
  id : z.regs[15] = 0
  filled : Bytes z.ram (inodeAddr i).toNat 8296 (fun _ => 0)
  frame : Frame (clearOutside i) m z.ram

theorem MkdirFill.cleared (h : MkdirFill m i x) (mt : Matches x y)
    (p : Direct.Fill.Post 0x123feb0 0x20470d (inodeAddr i) 8296 y z) :
    MkdirCleared m i z := by
  have keep : KeepsRegs [0,1,4] x.regs z.regs := mt.regs ▸ p.regs
  have value : Direct.Fill.value y = 0 := by
    unfold Direct.Fill.value
    rw [mt.regs]
    exact h.value
  refine ⟨p.pc,p.sp,(keep 5 (by decide) (by decide)).trans h.bp,
    (keep 3 (by decide) (by decide)).trans h.bx,(keep 12 (by decide) (by decide)).trans h.name,
    (keep 13 (by decide) (by decide)).trans h.idx,(keep 14 (by decide) (by decide)).trans h.inode,
    (keep 15 (by decide) (by decide)).trans h.id,by simpa only [value] using p.filled,?_⟩
  refine Frame.trans (m' := x.ram) ?_ ((mt.mem.mono fun _ hp => hp.1).trans (p.frame.mono ?_))
  · rw [h.ram]
    refine Frame.afterWrite _ _ _ (Frame.refl _) (by decide) ?_
    intro q hq lo hi
    simp only [BitVec.reduceToNat] at lo hi
    exact hq.2.1 ⟨by omega,by omega⟩
  · intro q hq
    refine ⟨hq.2.2,fun hit => hq.2.1 ?_⟩
    unfold Window at *
    simp only [BitVec.reduceToNat] at hit
    omega

end Kernel.Proofs.Direct.SlotModel.FsRun.Paths
