import Kernel.Proofs.FamilyVmRenameMove
import Kernel.Proofs.FamilyPathsReturnFilter

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Rename
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World
open Kernel.Proofs.Direct.ProcessRun (Regs)
open Kernel.Proofs.Direct.FsRun (poolWords RuntimeTables)
open Kernel.Proofs.KernelObjects.Ramfs (inodeAddr inodeAddr_bounds)
open Kernel.Proofs.Registry.PC
open Direct.LoaderBoundary (AvoidCert)
open Paths (PathEffect PathEffectF PathResultF)
open Paths.Remove (Room Change Untouched detached)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {rs : Regs} {m n : Ram} {x y : View} {o t d : Nat}

structure Live (rs : Regs) (m : Ram) (x : View) : Prop where
  sp : x.regs[4] = 0x123fee0
  bp : x.regs[5] = 0x123ff10
  saved : Saved rs x.ram
  ret : memLoad x.ram 0x123ff18 64 = 0x200cae
  effect : PathEffectF m x.ram

theorem Live.exit (h : Live rs m x) (pc : x.pc = 0x204b0e)
    (nb : x.regs[0] ≠ 0x4000000000000000) : PhysicalJournal.Cert 7 x (PathResultF rs m) :=
  (renameReturn pc h.sp h.saved h.ret).weaken fun _ ret => ret.resultF nb h.effect

theorem Live.keep (h : Live rs m x) (sp : y.regs[4] = x.regs[4]) (bp : y.regs[5] = x.regs[5])
    (ram : y.ram = x.ram) : Live rs m y :=
  ⟨sp.trans h.sp,bp.trans h.bp,ram ▸ h.saved,ram ▸ h.ret,ram ▸ h.effect⟩

theorem Live.invalid (h : Live rs m x) (pc : x.pc = 0x204bfb) :
    PhysicalJournal.Cert (2+7) x (PathResultF rs m) := by
  refine (Kernel.Proofs.Direct.SlotModel.FsRun.Rename.invalid pc).bind ?_
  rintro y ⟨ypc,ax,keep,ram⟩
  exact (h.keep (keep 4 (by decide) (by decide)) (keep 5 (by decide) (by decide)) ram).exit ypc
    (by rw [ax]; decide)

theorem Live.succeed (h : Live rs m x) (pc : x.pc = 0x204d0c) :
    PhysicalJournal.Cert (2+7) x (PathResultF rs m) := by
  refine (same pc).bind ?_
  rintro y ⟨ypc,ax,keep,ram⟩
  exact (h.keep (keep 4 (by decide) (by decide)) (keep 5 (by decide) (by decide)) ram).exit ypc
    (by rw [ax]; decide)

theorem Live.change (h : Live rs m x) {j : Nat} (hj : j < 256) (c : Change j 0x123fed8 x.ram n)
    (sp : y.regs[4] = 0x123fee0) (bp : y.regs[5] = 0x123ff10) (ram : y.ram = n) :
    Live rs m y := by
  have bounds := inodeAddr_bounds hj
  have s : (0x123fed8 : Addr).toNat = 0x123fed8 := rfl
  have fr : Frame (Window 0x123fef0 48) x.ram n := by
    refine c.frame.mono ?_
    intro p hp
    unfold Untouched Window at *
    omega
  refine ⟨sp,bp,?_,?_,?_⟩
  · rw [ram]
    exact h.saved.frame (fr.mono fun p hp => by unfold Window at *; omega)
  · rw [ram,fr.load (n := 64) ⟨by decide,by decide,fun p lo hi => by
      simp only [BitVec.reduceToNat] at lo hi
      unfold Window
      omega⟩]
    exact h.ret
  · rw [ram]
    refine h.effect.trans ⟨c.effect,c.frame.mono ?_⟩
    intro p hp
    unfold Untouched Window at *
    omega

theorem moveTail (n : Ram) (lo : 4 ≤ o) (ho : o < 256) (hd : d < 256) :
    ∃ cost, ∀ x, Live rs m x → x.ram = n → x.pc = 0x204cd7 →
      x.regs[15] = BitVec.ofNat 64 (8296*o) → x.regs[14] = (BitVec.ofNat 32 d).setWidth 64 →
      PhysicalJournal.Cert cost x (PathResultF rs m) := by
  have room : Room 0x123fed8 := ⟨by decide,by decide⟩
  obtain ⟨cost,last,ch,run⟩ := nameLoop (parentRam n o d) lo ho room 60 (j := 0) rfl (by decide)
  have pch : Change o 0x123fed8 n (parentRam n o d) :=
    parentChange lo ho room (BitVec.ofNat 32 d) (by simp; omega)
  refine ⟨2+(cost+(2+7)),fun x h ram pc r15 r14 => ?_⟩
  have wr : Writing n o x := ⟨h.sp,h.bp,r15,ram⟩
  refine (wr.parent pc ho r14).bind ?_
  rintro y ⟨ypc,ax,wy⟩
  refine (run y wy ypc ax).bind ?_
  rintro z ⟨zpc,zsp,zbp,zram⟩
  exact (h.change ho (ram ▸ pch.trans ch) zsp zbp zram).succeed zpc

theorem putThenMove (n : Ram) (lo : 4 ≤ t) (ht : t < 256) (lo' : 4 ≤ o) (ho : o < 256)
    (hd : d < 256) (rt : RuntimeTables w n) :
    ∃ cost, ∀ x, Live rs m x → x.ram = n → x.pc = 0x204cc4 →
      x.regs[12] = BitVec.ofNat 64 (8296*t) → x.regs[3] = (BitVec.ofNat 32 t).setWidth 64 →
      x.regs[15] = BitVec.ofNat 64 (8296*o) → x.regs[14] = (BitVec.ofNat 32 d).setWidth 64 →
      PhysicalJournal.Cert cost x (PathResultF rs m) := by
  let after := SlotModel.FsRecovery.Inode.output (memStore (detached n t) 0x123fed8 (0x204cd7#64))
    0x123fed8 0x123ff10 t
  obtain ⟨cost,run⟩ := moveTail (rs := rs) (m := m) after lo' ho hd
  refine ⟨2+((Direct.FsRecovery.Inode.cost (memStore (detached n t) 0x123fed8 (0x204cd7#64))
    0x123fed8 0x123ff10 t + 1)+cost),fun x h ram pc r12 bx r15 r14 => ?_⟩
  refine (clearTarget pc ht r12 bx h.sp).bind ?_
  rintro v ⟨call,vkeep⟩
  have vbp : v.regs[5] = 0x123ff10 := (vkeep 5 (by decide) (by decide)).trans h.bp
  have call' : PutCall t n v := by rw [← ram]; exact call
  have code := call'.run lo ht (rt)
  rw [vbp] at code
  refine code.bind ?_
  rintro y ⟨ypc,ysp,ykeep,ch,yram⟩
  have keep := vkeep.mono (d := [0,1,2,4,6,7]) (by intro j hj; simp at hj ⊢; omega) |>.trans ykeep
  have ybp : y.regs[5] = 0x123ff10 := (ykeep 5 (by decide) (by decide)).trans vbp
  have live : Live rs m y := h.change ht (ram ▸ ch) ysp ybp rfl
  exact run y live yram ypc ((keep 15 (by decide) (by decide)).trans r15)
    ((keep 14 (by decide) (by decide)).trans r14)

end Kernel.Proofs.Direct.SlotModel.FsRun.Rename
