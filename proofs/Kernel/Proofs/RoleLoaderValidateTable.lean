import Kernel.Proofs.RoleLoaderValidateCheck
import Kernel.Proofs.ProcRecoveryPresent

namespace Kernel.Proofs.Direct.ProcRecovery.Validate
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Guarantees Kernel.Proofs.KernelObjects.ElfLoader Kernel.Proofs.KernelObjects.Ramfs
open Kernel.Proofs.Direct.ProcRecovery.Load (ITrackP refView)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false

def Low (p : Addr) : Prop := ¬ Window 0x123fd98 136 p ∧ ¬ Window 0x6295c0 896 p

variable {w : InitialWorld} {i : Fin 16} {K D : Addr → Prop} {x y z : View} {n : Nat}

theorem Body.step (h : Caller 0x123fe00 0x201c12 0x123fec0 0x123fea8 x) (b : Body x n y)
    (fr : Frame Low y.ram z.ram) (sp : z.regs[4] = 0x123fe20) (bp : z.regs[5] = y.regs[5])
    (bx : z.regs[3] = y.regs[3]) (r13 : z.regs[13] = y.regs[13]) (r15 : z.regs[15] = y.regs[15])
    (present : Direct.Present z.ram) : Body x n z := by
  have e0 : (0x123fe00 : Addr).toNat = 0x123fe00 := rfl
  have e104 : ((0x123fe00 : Addr) + 104).toNat = 0x123fe68 := by decide
  refine ⟨sp,bp.trans b.bp,bx.trans b.error,r13.trans b.r13,r15.trans b.r15,?_,?_,?_,present⟩
  · refine b.head.trans (fr.mono fun p hp => ?_)
    unfold Window at hp
    unfold Low Window
    omega
  · refine b.frame.trans (fr.mono fun p hp => ?_)
    unfold preserved scratch Window at hp
    unfold Low Window
    omega
  · refine UserCopy.Words.frame b.words h.saved (fr.mono fun p hp => ?_)
    unfold Window at hp
    unfold Low Window
    omega

theorem keep_size {m t : Ram} (fr : Frame (keep 0x123fe00 0x123fea8) m t) (nb : n < 256) :
    inoSize t n = inoSize m n := by
  have e0 : (0x123fe00 : Addr).toNat = 0x123fe00 := rfl
  have e1 : (0x123fea8 : Addr).toNat = 0x123fea8 := rfl
  have ia := inodeAddr_toNat nb
  have e : (inodeAddr n + 8).toNat = 0x222ae0 + 8296*n + 8 := by
    rw [show (8 : Addr) = BitVec.ofNat 64 8 from rfl,addr_sum _ _ (by rw [ia]; omega),ia]
  unfold inoSize
  apply fr.load
  exact ⟨by rw [e]; omega,by rw [e]; omega,fun p lo hi => by unfold keep outside scratch Window; omega⟩

theorem keep_blk {m t : Ram} (fr : Frame (keep 0x123fe00 0x123fea8) m t) (nb : n < 256)
    {j : Nat} (hj : j < 2048) : inoBlk t n j = inoBlk m n j := by
  have e0 : (0x123fe00 : Addr).toNat = 0x123fe00 := rfl
  have e1 : (0x123fea8 : Addr).toNat = 0x123fea8 := rfl
  have ba := blkAddr_toNat nb hj
  unfold inoBlk
  apply fr.load
  exact ⟨by rw [ba]; omega,by rw [ba]; omega,fun p lo hi => by unfold keep outside scratch Window; omega⟩

theorem keep_high {m t : Ram} (fr : Frame (keep 0x123fe00 0x123fea8) m t) :
    ∀ p : Addr, 0x100000000 ≤ p.toNat → peek t p = peek m p := by
  have e0 : (0x123fe00 : Addr).toNat = 0x123fe00 := rfl
  have e1 : (0x123fea8 : Addr).toNat = 0x123fea8 := rfl
  intro p hp
  exact fr p (by unfold keep outside scratch Window; omega)

theorem keep_rec {m t : Ram} (fr : Frame (keep 0x123fe00 0x123fea8) m t) :
    elfSrcKind t 0x123fec0 = elfSrcKind m 0x123fec0 ∧
    elfSrcIno t 0x123fec0 = elfSrcIno m 0x123fec0 ∧
    elfSrcSize t 0x123fec0 = elfSrcSize m 0x123fec0 := by
  have e0 : (0x123fe00 : Addr).toNat = 0x123fe00 := rfl
  have e1 : (0x123fea8 : Addr).toNat = 0x123fea8 := rfl
  have a0 : (0x123fec0 : Addr).toNat = 0x123fec0 := rfl
  have a4 : ((0x123fec0 : Addr) + 4).toNat = 0x123fec4 := by decide
  have a16 : ((0x123fec0 : Addr) + 16).toNat = 0x123fed0 := by decide
  unfold elfSrcKind elfSrcIno elfSrcSize
  refine ⟨fr.load ⟨by rw [a0]; omega,by rw [a0]; omega,fun p lo hi => ?_⟩,
    fr.load ⟨by rw [a4]; omega,by rw [a4]; omega,fun p lo hi => ?_⟩,
    fr.load ⟨by rw [a16]; omega,by rw [a16]; omega,fun p lo hi => ?_⟩⟩
  all_goals unfold keep outside scratch Window
  all_goals omega

theorem keep_source {m t : Ram} (fr : Frame (keep 0x123fe00 0x123fea8) m t) :
    Frame SlotModel.FsRun.Read.SourceBytesOutsideProcesses m t := by
  have e0 : (0x123fe00 : Addr).toNat = 0x123fe00 := rfl
  have e1 : (0x123fea8 : Addr).toNat = 0x123fea8 := rfl
  refine fr.mono fun p hp => ?_
  unfold keep outside scratch Window
  rcases hp with hp | ⟨lo,hi⟩ | ⟨lo,hi⟩ | pool
  · unfold Window at hp; omega
  · omega
  · omega
  · have := Nat.le_trans
      (show 2^32 ≤ Kernel.Spec.Layout.c6iMetalLayout.ramfsPool.base.toNat by decide) pool.1
    omega

def tabOff (x : View) (n : Nat) : Addr := Table.startOff (hdr x n)
def tabLen (x : View) (n : Nat) : Nat := 56 * (Count.value (hdr x n)).toNat

def Tab (x : View) (n : Nat) (f : View) : Prop :=
  ∀ j, j < tabLen x n → peek f.ram (elfPhdrsAddr + bump j) =
    some (SlotModel.FsRun.Read.fileByte x.ram n ((tabOff x n).toNat + j))

def readCost (x : View) (n : Nat) : Nat :=
  SlotModel.FsRun.Read.cost (refView x (tabOff x n) (bump (tabLen x n))) n

def tableCost (x : View) (n : Nat) (k : Nat) : Nat :=
  if Count.rejects (Count.value (hdr x n)) = true then 4 + 9
  else 17 + if (tabOff x n).toNat + tabLen x n ≤ (inoSize x.ram n).toNat then
    20 + (readCost x n + (5 + (4 + (9 + k)))) else 21 + (2 + 9)

end Kernel.Proofs.Direct.ProcRecovery.Validate
