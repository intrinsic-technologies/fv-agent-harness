import Kernel.Proofs.RoleLoaderValidateHead
import Kernel.Proofs.RoleLoaderValidateFrame

namespace Kernel.Proofs.Direct.ProcRecovery.Validate
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Guarantees Kernel.Proofs.KernelObjects.ElfLoader Kernel.Proofs.KernelObjects.Ramfs
open Kernel.Proofs.Direct.ProcRecovery.Load (ITrackP)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
set_option linter.unusedSimpArgs false

def hdr (x : View) (n : Nat) : Ram :=
  put x.ram 0x629580 64 (fun j => SlotModel.FsRun.Read.fileByte x.ram n j)

variable {w : InitialWorld} {i : Fin 16} {K D : Addr → Prop} {x y z : View} {n : Nat}

theorem HeadRead.head (h : HeadRead x n y) : Frame (Window 0x629580 64) (hdr x n) y.ram := by
  intro p hp
  unfold Window at hp
  have e : (0x629580 : Addr) + bump (p.toNat - 0x629580) = p := by
    apply BitVec.eq_of_toNat_eq
    rw [show bump (p.toNat - 0x629580) = BitVec.ofNat 64 (p.toNat - 0x629580) from rfl,
      addr_sum _ _ (by simp only [BitVec.reduceToNat]; omega)]
    simp only [BitVec.reduceToNat]
    omega
  have hy := h.header (p.toNat - 0x629580) (by omega)
  rw [e] at hy
  have hin : 0x629580 ≤ p.toNat ∧ p.toNat < 0x629580 + 64 := by omega
  rw [hy,hdr,peek_put _ _ _ _ _ (by decide),ite_eq_left hin]

theorem load_head {m m' : Ram} (fr : Frame (Window 0x629580 64) m m') {a : Addr} {k : Nat}
    (lo : 0x629580 ≤ a.toNat) (hi : a.toNat + k/8 ≤ 0x6295c0) : memLoad m' a k = memLoad m a k :=
  fr.load ⟨by omega,by omega,fun p l u => by unfold Window; omega⟩

def hcost (c0 c1 c2 c3 c4 c5 : BitVec 8) (w0 w1 : BitVec 16) : Nat :=
  (if c0 = 0x7f then 2 + if c1 = 0x45 then 2 + if c2 = 0x4c then 2 + if c3 = 0x46 then
    2 + if c4 = 2 then 2 + if c5 = 1 then 2 + 0 else 2 else 2 else 2 else 2 else 2 else 2) +
  if (c0 == 0x7f && (c1 == 0x45 && (c2 == 0x4c && (c3 == 0x46 && (c4 == 2 && (c5 == 1 && true)))))) = true
  then (if w0 = 2 then if w1 = 0x3e then 6 else 4 else 2) else 0

theorem cost_hcost (m : Ram) : Header.cost m = hcost (memLoad m 0x629580 8) (memLoad m 0x629581 8)
    (memLoad m 0x629582 8) (memLoad m 0x629583 8) (memLoad m 0x629584 8) (memLoad m 0x629585 8)
    (memLoad m 0x629590 16) (memLoad m 0x629592 16) := rfl

theorem cost_head {m m' : Ram} (fr : Frame (Window 0x629580 64) m m') :
    Header.cost m' = Header.cost m := by
  have b0 : memLoad m' 0x629580 8 = memLoad m 0x629580 8 := load_head fr (by decide) (by decide)
  have b1 : memLoad m' 0x629581 8 = memLoad m 0x629581 8 := load_head fr (by decide) (by decide)
  have b2 : memLoad m' 0x629582 8 = memLoad m 0x629582 8 := load_head fr (by decide) (by decide)
  have b3 : memLoad m' 0x629583 8 = memLoad m 0x629583 8 := load_head fr (by decide) (by decide)
  have b4 : memLoad m' 0x629584 8 = memLoad m 0x629584 8 := load_head fr (by decide) (by decide)
  have b5 : memLoad m' 0x629585 8 = memLoad m 0x629585 8 := load_head fr (by decide) (by decide)
  have w0 : memLoad m' 0x629590 16 = memLoad m 0x629590 16 := load_head fr (by decide) (by decide)
  have w1 : memLoad m' 0x629592 16 = memLoad m 0x629592 16 := load_head fr (by decide) (by decide)
  rw [cost_hcost m',cost_hcost m,b0,b1,b2,b3,b4,b5,w0,w1]

theorem fields_head {m m' : Ram} (fr : Frame (Window 0x629580 64) m m') :
    Header.Fields m' ↔ Header.Fields m := by
  have b0 : memLoad m' 0x629580 8 = memLoad m 0x629580 8 := load_head fr (by decide) (by decide)
  have b1 : memLoad m' 0x629581 8 = memLoad m 0x629581 8 := load_head fr (by decide) (by decide)
  have b2 : memLoad m' 0x629582 8 = memLoad m 0x629582 8 := load_head fr (by decide) (by decide)
  have b3 : memLoad m' 0x629583 8 = memLoad m 0x629583 8 := load_head fr (by decide) (by decide)
  have b4 : memLoad m' 0x629584 8 = memLoad m 0x629584 8 := load_head fr (by decide) (by decide)
  have b5 : memLoad m' 0x629585 8 = memLoad m 0x629585 8 := load_head fr (by decide) (by decide)
  have w0 : memLoad m' 0x629590 16 = memLoad m 0x629590 16 := load_head fr (by decide) (by decide)
  have w1 : memLoad m' 0x629592 16 = memLoad m 0x629592 16 := load_head fr (by decide) (by decide)
  have w2 : memLoad m' 0x6295b6 16 = memLoad m 0x6295b6 16 := load_head fr (by decide) (by decide)
  simp only [Header.Fields,Magic.Valid,WordCompare.Elf.Valid,b0,b1,b2,b3,b4,b5,w0,w1,w2]

structure Body (x : View) (n : Nat) (y : View) : Prop where
  sp : y.regs[4] = 0x123fe20
  bp : y.regs[5] = 0x123fe90
  error : y.regs[3] = negEnoexec
  r13 : y.regs[13] = 0x123fea8
  r15 : y.regs[15] = 0x123fec0
  head : Frame (Window 0x629580 64) (hdr x n) y.ram
  frame : Frame (preserved 0x123fe00) (initial 0x123fe00 x) y.ram
  words : UserCopy.Words (0x123fe00+104) 0x201c12 x y.ram
  present : Direct.Present y.ram

theorem HeadRead.body (h : HeadRead x n y) : Body x n y :=
  ⟨h.sp,h.bp,h.error,h.r13,h.r15,h.head,h.pframe,h.words,h.present⟩

theorem Body.same (b : Body x n y) (regs : z.regs = y.regs) (ram : z.ram = y.ram) : Body x n z := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [regs]; exact b.sp
  · rw [regs]; exact b.bp
  · rw [regs]; exact b.error
  · rw [regs]; exact b.r13
  · rw [regs]; exact b.r15
  · rw [ram]; exact b.head
  · rw [ram]; exact b.frame
  · rw [ram]; exact b.words
  · rw [ram]; exact b.present

theorem Body.kept (h : Caller 0x123fe00 0x201c12 0x123fec0 0x123fea8 x) (b : Body x n y) :
    Frame (keep 0x123fe00 0x123fea8) x.ram y.ram := by
  have e0 : (0x123fe00 : Addr).toNat = 0x123fe00 := rfl
  have e1 : (0x123fea8 : Addr).toNat = 0x123fea8 := rfl
  refine (h.savedFrame.mono fun p hp => ?_).trans (b.frame.mono fun p hp => ?_)
  · unfold keep outside scratch Window at hp
    unfold Window
    omega
  · unfold keep outside scratch Window at hp
    unfold preserved scratch Window
    omega

structure Failed (x z : View) : Prop where
  pc : z.pc = 0x201c12
  sp : z.regs[4] = 0x123fea0
  bx : z.regs[3] = x.regs[3]
  bp : z.regs[5] = x.regs[5]
  r12 : z.regs[12] = x.regs[12]
  r13 : z.regs[13] = x.regs[13]
  r14 : z.regs[14] = x.regs[14]
  r15 : z.regs[15] = x.regs[15]
  result : z.regs[0] = negEnoexec
  frame : Frame (keep 0x123fe00 0x123fea8) x.ram z.ram

def checkCost (x : View) (n : Nat) : Nat := headCost x n + Header.cost (hdr x n)

end Kernel.Proofs.Direct.ProcRecovery.Validate
