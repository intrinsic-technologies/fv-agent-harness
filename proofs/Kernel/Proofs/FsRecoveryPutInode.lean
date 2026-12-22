import Kernel.Proofs.FsRecoveryInodeExact
import Kernel.Proofs.FsRecoveryPutStack

namespace Kernel.Proofs.Direct.SlotModel.FsRecovery.Close
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.KernelObjects.FdPipe Kernel.Proofs.KernelObjects.FdPipe.Linked
open Kernel.Proofs.KernelObjects.Ramfs
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxHeartbeats 360000
set_option maxRecDepth 8192

variable {m : Ram} {x : View} {o : BitVec 32} {j : Fin 128} {i words : Nat} {s bp : Addr}

theorem inode_ea (o : BitVec 32) :
    o.setWidth 64 * 8296#64 + 0x222b00#64 = inodeRefs o.toNat :=
  OfilePut.addr_inode o

theorem refsOffset (hi : i < 256) : (inodeRefs i).toNat = (inodeAddr i).toNat + 32 := by
  rw [inodeRefs,BitVec.toNat_ofNat,inodeAddr_toNat hi]
  omega

theorem refsRoom (hi : i < 256) : Inside Workspace (inodeRefs i) 4 := by
  have := inodeAddr_bounds hi
  unfold Inside
  rw [refsOffset hi]
  exact ⟨by omega,by omega,fun _ _ _ => .inl (by omega)⟩

def decInode (m : Ram) (i : Nat) :=
  memStore m (inodeRefs i) (memLoad m (inodeRefs i) 32 - 1)

def inodeEntry (m : Ram) (s : Addr) (i : Nat) :=
  memStore (decInode m i) (s-8) 0x202274#64

theorem inodeEntry_inv (hi : i < 256) (st : Room s 16) (inv : RamfsInv words m) :
    RamfsInv words (inodeEntry m s i) := by
  have dec : RamfsInv words (decInode m i) :=
    inv.store_hdr hi _ (refsOffset hi) (by decide) (by decide)
  exact dec.frame_high (Direct.FsRecovery.Inode.saved_frame (st.inode (by decide)) _ _)
    (Direct.FsRecovery.Inode.saved_high (st.inode (by decide)))

theorem inodeEntry_secret {nk : Nat} {ksz : Addr}
    (hi : i < 256) (st : Room s 16) (sec : SecretInv nk ksz m) :
    SecretInv nk ksz (inodeEntry m s i) := by
  have dec : SecretInv nk ksz (decInode m i) :=
    sec.store_hdr hi _ (refsOffset hi) (by decide) (.inr (.inl (by decide)))
  exact dec.frame_high (Direct.FsRecovery.Inode.saved_frame (st.inode (by decide)) _ _)
    (Direct.FsRecovery.Inode.saved_high (st.inode (by decide)))

structure Called (x : View) (s : Addr) (i : Nat) (y : View) : Prop where
  pc : y.pc = 0x2032e0
  sp : y.regs[4] = s-8
  arg : y.regs[7].setWidth 32 = BitVec.ofNat 32 i
  keep : KeepsRegs [0,4,7] x.regs y.regs
  ram : y.ram = inodeEntry x.ram s i

theorem callInode (pc : x.pc = 0x20225b) (row : x.regs[0] = BitVec.ofNat 64 (3*j.val))
    (arg : memLoad x.ram (fileField j 8) 32 = o) (hi : o.toNat < 256)
    (sp : x.regs[4] = s) (st : Room s 16) :
    Cert 4 x (Called x s o.toNat) := by
  apply Cert.atPc pc
  slot_step ip20225b with [row,obj_ea,arg]
  · exact (file j (by decide : 8 ≤ 8)).mono fun _ => Workspace.input
  slot_step ip202262 with [arg]
  slot_step ip202269 with [decMem32,inode_ea,Direct.RandomRun.dec_value]
  · exact refsRoom hi
  refine Cert.call ip20226f 0x2032e0 0x202274 (by decide +kernel) rfl (by decide) rfl ?_ ?_
  all_goals try direct_normalize
  · rw [sp]; exact st.save (by decide)
  apply Cert.done
  refine ⟨rfl,?_,?_,?_,?_⟩
  · simp [sp]
  · simp
  · intro k hk free
    simp at free
    simp (disch := omega)
  · rw [sp]
    rfl

def inodeCost (m : Ram) (s bp : Addr) (i : Nat) :=
  4 + (Direct.FsRecovery.Inode.cost (inodeEntry m s i) (s-8) bp i + 1)

def inodeMemory (m : Ram) (s bp : Addr) (i : Nat) :=
  Inode.output (inodeEntry m s i) (s-8) bp i

structure InodeExit (x : View) (s bp : Addr) (i words : Nat) (y : View) : Prop where
  pc : y.pc = 0x2022ad
  keep : KeepsRegs [0,1,2,6,7] x.regs y.regs
  ram : y.ram = inodeMemory x.ram s bp i
  effect : Direct.FsRecovery.Inode.Effects words i (inodeEntry x.ram s i) (s-8) bp y.ram

theorem putInode (pc : x.pc = 0x20225b) (row : x.regs[0] = BitVec.ofNat 64 (3*j.val))
    (arg : memLoad x.ram (fileField j 8) 32 = o) (hi : o.toNat < 256)
    (sp : x.regs[4] = s) (rbp : x.regs[5] = bp) (st : Room s 16)
    (hw : words ≤ 0x40000) (inv : RamfsInv words x.ram) :
    Cert (inodeCost x.ram s bp o.toNat) x (InodeExit x s bp o.toNat words) := by
  unfold inodeCost
  apply (callInode pc row arg hi sp st).bind
  intro y h
  have inv' : RamfsInv words y.ram := by
    rw [h.ram]
    exact inodeEntry_inv hi st inv
  have ret : memLoad y.ram (s-8) 64 = 0x202274 := by
    rw [h.ram,inodeEntry]
    exact memLoad_memStore_same64 _ _ _
  have bp' := (h.keep 5 (by decide) (by decide)).trans rbp
  have cert := Inode.ramfs_inode_put_exact hi hw inv'
    ((Room.next (n := 8) st).inode (by decide)) (by decide) h.pc h.sp h.arg ret
  rw [h.ram,bp'] at cert
  apply cert.bind
  rintro z ⟨hz,mem⟩
  refine Cert.jump ip202274 0x2022ad (by decide +kernel) (by decide) hz.pc ?_
  apply Cert.done
  refine ⟨rfl,?_,mem,?_⟩
  · intro k hk free
    change z.regs[k] = x.regs[k]
    by_cases eq : k = 4
    · subst k
      rw [hz.sp,BitVec.sub_add_cancel,sp]
    · simp at free
      exact (hz.regs k hk (by simp; omega)).trans (h.keep k hk (by simp; omega))
  · have e := hz.effects
    rw [h.ram,bp'] at e
    exact e

end Kernel.Proofs.Direct.SlotModel.FsRecovery.Close
