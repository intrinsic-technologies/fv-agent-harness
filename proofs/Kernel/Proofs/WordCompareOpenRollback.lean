import Kernel.Proofs.FsRecoveryInodeExact
import Kernel.Proofs.WordCompareOpenCut
import Kernel.Proofs.WordCompareOpenRoute

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Open.Rollback
open X86.Machine X86Proofs X86Proofs.Refine Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.KernelObjects.Ramfs (inodeAddr inodeAddr_bounds fieldAddr_toNat RamfsInv SecretInv)
open Direct.FsRecovery.Inode (links_ea)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 370000

variable {x y z : View} {i words : Nat} {m : Ram}

def unlinked (m : Ram) (i : Nat) := memStore m (inodeAddr i + 28) (0#32)
def entry (m : Ram) (i : Nat) := pushed (unlinked m i) 0x203eea

theorem links (hi : i < 256) : (inodeAddr i + 28).toNat = (inodeAddr i).toNat + 28 :=
  fieldAddr_toNat hi (c := 28) (by decide)

theorem entry_inv (hi : i < 256) (inv : RamfsInv words m) : RamfsInv words (entry m i) := by
  have clear : RamfsInv words (unlinked m i) :=
    inv.store_hdr hi _ (links hi) (by decide) (by decide)
  exact clear.frame_high (pushed_frame _ _) ret_high

structure Called (x : View) (i : Nat) (y : View) : Prop where
  pc : y.pc = 0x2032e0
  sp : y.regs[4] = 0x123fec8
  bp : y.regs[5] = x.regs[5]
  bx : y.regs[3] = x.regs[0]
  arg : y.regs[7].setWidth 32 = BitVec.ofNat 32 i
  ram : y.ram = entry x.ram i

theorem call (hi : i < 256) (pc : x.pc = 0x203ed3) (sp : x.regs[4] = 0x123fed0)
    (base : x.regs[12] = BitVec.ofNat 64 (8296*i))
    (ino : x.regs[15].setWidth 32 = BitVec.ofNat 32 i) :
    Cert 4 x (Called x i) := by
  apply Cert.atPc pc
  slot_step ip203ed3 with [base,links_ea]
  · exact (FsRecovery.Inode.inode hi).sub 28 4 (by decide)
  slot_step ip203edf with [Direct.PrepCert.Form.move32X]
  slot_step ip203ee2 with []
  refine Cert.call ip203ee5 0x2032e0 0x203eea (by decide) rfl (by decide) rfl ?_ ?_
  · direct_normalize
    slot_guard [sp]
  direct_normalize
  apply Cert.done
  simp only [sp]
  exact ⟨rfl,by simp,by simp,by simp,by simpa using ino,rfl⟩

theorem prepare (hi : i < 256) (pc : x.pc = 0x203ece) (sp : x.regs[4] = 0x123fed0)
    (base : x.regs[12] = BitVec.ofNat 64 (8296*i))
    (ino : x.regs[15].setWidth 32 = BitVec.ofNat 32 i)
    (made : x.regs[13].setWidth 32 ≠ 0) : Cert 6 x (Called x i) := by
  refine (Route.rollback pc).bind (m := 4) ?_
  rintro a ⟨ip,regs,ram⟩
  rw [ite_eq_right made] at ip
  apply (call hi ip (by rw [regs,sp]) (by rw [regs,base]) (by rw [regs,ino])).weaken
  intro b h
  exact ⟨h.pc,h.sp,by rw [h.bp,regs],by rw [h.bx,regs],h.arg,by rw [h.ram,ram]⟩

def output (m : Ram) (bp : Addr) (i : Nat) :=
  FsRecovery.Inode.output (entry m i) 0x123fec8 bp i

structure Post (x : View) (words i : Nat) (z : View) : Prop where
  pc : z.pc = 0x203efe
  sp : z.regs[4] = 0x123fed0
  error : z.regs[0] = x.regs[0]
  effects : Direct.FsRecovery.Inode.Effects words i (entry x.ram i) 0x123fec8 x.regs[5] z.ram
  ram : z.ram = output x.ram x.regs[5] i

theorem back (h : Called x i y)
    (g : Direct.FsRecovery.Inode.Exit y 0x123fec8 0x203eea i words z)
    (mem : z.ram = output x.ram x.regs[5] i) : Cert 2 z (Post x words i) := by
  have bx := (g.regs 3 (by decide) (by decide)).trans h.bx
  have sp : z.regs[4] = 0x123fed0 := g.sp
  have effect := g.effects
  rw [h.ram,h.bp] at effect
  apply Cert.atPc g.pc
  slot_step ip203eea with []
  refine Cert.jump ip203eed 0x203efe (by decide) (by decide) rfl ?_
  apply Cert.done
  exact ⟨rfl,by simpa using sp,by simpa using bx,effect,mem⟩

def cost (m : Ram) (bp : Addr) (i : Nat) :=
  6 + (Direct.FsRecovery.Inode.cost (entry m i) 0x123fec8 bp i + 2)

theorem run (hi : i < 256) (hw : words ≤ 0x40000) (inv : RamfsInv words x.ram)
    (pc : x.pc = 0x203ece) (sp : x.regs[4] = 0x123fed0)
    (base : x.regs[12] = BitVec.ofNat 64 (8296*i))
    (ino : x.regs[15].setWidth 32 = BitVec.ofNat 32 i)
    (made : x.regs[13].setWidth 32 ≠ 0) :
    Cert (cost x.ram x.regs[5] i) x (Post x words i) := by
  unfold cost
  apply (prepare hi pc sp base ino made).bind
  intro y h
  have inv' : RamfsInv words y.ram := by rw [h.ram]; exact entry_inv hi inv
  have ret : memLoad y.ram 0x123fec8 64 = 0x203eea := by rw [h.ram,entry,pushed_ret]
  have steps := FsRecovery.Inode.ramfs_inode_put_exact hi hw inv' Ofile.stack
    (by decide) h.pc h.sp h.arg ret
  rw [h.ram,h.bp] at steps
  apply steps.bind
  rintro z ⟨g,mem⟩
  exact back h g mem

end Kernel.Proofs.Direct.SlotModel.FsRun.Open.Rollback
