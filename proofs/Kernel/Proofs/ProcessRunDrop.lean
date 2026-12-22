import Kernel.Proofs.ProcessRunRelease
import Kernel.Proofs.FsRecoveryPutInode

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.Direct.ProcessRun Kernel.Proofs.KernelObjects.Proc
open Kernel.Proofs.KernelObjects.Ramfs
open FsRecovery.Close (Room)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 360000

variable {i : Fin 16} {a bp : Addr} {m n : Ram} {x y : View} {words nk : Nat} {ksz : Addr}

theorem openRefs_addr {v : BitVec 32} (small : v.toNat < 256) :
    (inodeRefs v).toNat = (inodeAddr v.toNat).toNat + 32 := by
  exact (congrArg BitVec.toNat (FsRecovery.Close.inode_ea v)).trans
    (FsRecovery.Close.refsOffset small)

def outsideDrop (m : Ram) (i : Fin 16) (a q : Addr) :=
  ¬ Window (0x20d210 + 912*i.val + 724) 4 q ∧
  ¬ Window ((cwd m i).toNat * 8296 + 0x222b00) 4 q ∧ ¬ Window (a-8).toNat 8 q

theorem drop_frame (room : Room a 80) (small : (cwd m i).toNat < 256) :
    Frame (outsideDrop m i a) m (dropCwd m i a) := by
  have base := field_nat i (off := 724) (by decide)
  have ref := inodeRefs_toNat small
  have prev := (room.inode (by decide)).prev
  unfold Room at room
  unfold dropCwd
  refine Frame.afterWrite _ _ _
    (Frame.afterWrite _ _ _ (Frame.afterWrite _ _ _ (Frame.refl _) (by omega) ?_)
      (by omega) ?_) (by omega) ?_
  all_goals
    intro q h lo hi
    unfold outsideDrop Window at h
    omega

theorem drop_inv (room : Room a 80) (small : (cwd m i).toNat < 256)
    (inv : RamfsInv words m) : RamfsInv words (dropCwd m i a) := by
  have base := field_nat i (off := 724) (by decide)
  have prev := (room.inode (by decide)).prev
  unfold Room at room
  unfold dropCwd
  refine RamfsInv.store_high ?_ _ (by omega) (by omega)
  exact (inv.store_low (a := fieldAddr i 724) 0#32 (by omega)).store_hdr small _ (openRefs_addr small) (by decide)
    (.inr (.inr (by decide)))

theorem drop_secret (room : Room a 80) (small : (cwd m i).toNat < 256)
    (sec : SecretInv nk ksz m) : SecretInv nk ksz (dropCwd m i a) := by
  have base := field_nat i (off := 724) (by decide)
  have prev := (room.inode (by decide)).prev
  unfold Room at room
  unfold dropCwd
  refine SecretInv.store_high ?_ _ (by omega) (by omega)
  exact (sec.store_low (a := fieldAddr i 724) 0#32 (by omega)).store_hdr small _ (openRefs_addr small) (by decide)
    (.inr (.inl (by decide)))

def directoryCost (m : Ram) (i : Fin 16) (a bp : Addr) :=
  5 + Direct.FsRecovery.Inode.cost (dropCwd m i a) (a-8) bp (cwd m i).toNat

structure DirectoryDone (x : View) (i : Fin 16) (a : Addr) (words : Nat) (y : View) : Prop where
  pc : y.pc = 0x200fbd
  sp : y.regs[4] = a
  keep : KeepsRegs [0,1,2,4,6,7] x.regs y.regs
  effect : Direct.FsRecovery.Inode.Effects words (cwd x.ram i).toNat
    (dropCwd x.ram i a) (a-8) x.regs[5] y.ram
  ram : y.ram = FsRecovery.Inode.output (dropCwd x.ram i a) (a-8) x.regs[5] (cwd x.ram i).toNat

theorem exit_directory (pc : x.pc = 0x200f9b) (sp : x.regs[4] = a)
    (arg : x.regs[3] = entryAddr i) (room : Room a 80) (small : (cwd x.ram i).toNat < 256)
    (hw : words ≤ 0x40000) (inv : RamfsInv words x.ram) :
    Cert (directoryCost x.ram i a x.regs[5]) x (DirectoryDone x i a words) := by
  unfold directoryCost
  apply (exit_inode_call pc sp arg room small).bind
  intro y h
  have st := (Room.next (n := 72) room).inode (by decide)
  have hy : RamfsInv words y.ram := by
    rw [h.ram]
    exact drop_inv room small inv
  have idx : y.regs[7].setWidth 32 = BitVec.ofNat 32 (cwd x.ram i).toNat := by
    rw [h.arg]
    simp
  have step := FsRecovery.Inode.ramfs_inode_put_exact (dest := 0x200fbd)
    small hw hy st (by decide) h.pc h.sp idx h.ret
  have bp := h.keep 5 (by decide) (by decide)
  rw [h.ram,bp] at step
  apply step.weaken
  rintro z ⟨hz,out⟩
  refine ⟨hz.pc,by simpa only [BitVec.sub_add_cancel] using hz.sp,h.keep.trans hz.regs,?_,?_⟩
  · have e := hz.effects
    rw [h.ram,bp] at e
    exact e
  · exact out

end Kernel.Proofs.Direct.SlotModel.ProcessRun
