import Kernel.Proofs.FsRecoveryPutKind
import Kernel.Proofs.FsRecoveryPutEndpoints
import Kernel.Proofs.FsRecoveryPutInode

namespace Kernel.Proofs.Direct.SlotModel.FsRecovery.Close
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.KernelObjects.FdPipe Kernel.Proofs.KernelObjects.FdPipe.Linked
open Kernel.Proofs.KernelObjects.Ramfs (RamfsInv)
set_option autoImplicit false
set_option maxHeartbeats 360000
set_option maxRecDepth 8192

variable {m n : Ram} {x : View} {v o : BitVec 32} {j : Fin 128} {words : Nat} {s bp : Addr}

def releaseCost (m : Ram) (s bp : Addr) (v o : BitVec 32) :=
  if v = 3 then 2 + readerCost m o.toNat else
  if v = 4 then 2 + (2 + writerCost m o.toNat) else inodeCost m s bp o.toNat

def releaseMemory (m : Ram) (s bp : Addr) (v o : BitVec 32) :=
  if v = 3 then pipeMemory m o.toNat 4 else
  if v = 4 then pipeMemory m o.toNat 8 else inodeMemory m s bp o.toNat

inductive Released (m : Ram) (s bp : Addr) (v o : BitVec 32) (words : Nat) (n : Ram) : Prop where
  | pipe (off : Nat) (which : (v = 3 ∧ off = 4) ∨ (v = 4 ∧ off = 8))
      (bound : o.toNat < 16) (ram : n = pipeMemory m o.toNat off)
  | inode (which : v = 1 ∨ v = 2) (bound : o.toNat < 256)
      (ram : n = inodeMemory m s bp o.toNat)
      (effect : Direct.FsRecovery.Inode.Effects words o.toNat (inodeEntry m s o.toNat) (s-8) bp n)

theorem Released.ram (h : Released m s bp v o words n) : n = releaseMemory m s bp v o := by
  cases h with
  | pipe off which _ mem =>
    rcases which with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simpa [releaseMemory] using mem
  | inode which _ mem _ =>
    rcases which with rfl | rfl <;> simpa [releaseMemory] using mem

structure Resolved (x : View) (s bp : Addr) (v o : BitVec 32) (words : Nat) (y : View) : Prop where
  pc : y.pc = 0x2022ad
  keep : KeepsRegs [0,1,2,6,7] x.regs y.regs
  effect : Released x.ram s bp v o words y.ram

theorem resolveReader (pc : x.pc = 0x20221d) (row : x.regs[0] = BitVec.ofNat 64 (3*j.val))
    (rcx : x.regs[1] = (3#32).setWidth 64) (arg : memLoad x.ram (fileField j 8) 32 = o)
    (hp : o.toNat < 16) :
    Cert (2 + readerCost x.ram o.toNat) x (Resolved x s bp 3 o words) := by
  apply (isReader pc rcx).bind
  rintro y ⟨ip,regs,ram⟩
  have cert := putReader (ip.trans (ite_eq_left rfl))
    (by rw [regs]; exact row) (by rw [ram]; exact arg) hp (j := j)
  rw [ram] at cert
  apply cert.weaken
  intro z h
  refine ⟨h.pc,?_,.pipe 4 (.inl ⟨rfl,rfl⟩) hp h.ram⟩
  rw [← regs]
  exact h.keep.mono (by intro k hk; simp at hk ⊢; omega)

theorem resolveWriter (pc : x.pc = 0x20221d) (row : x.regs[0] = BitVec.ofNat 64 (3*j.val))
    (rcx : x.regs[1] = (4#32).setWidth 64) (arg : memLoad x.ram (fileField j 8) 32 = o)
    (hp : o.toNat < 16) :
    Cert (2 + (2 + writerCost x.ram o.toNat)) x (Resolved x s bp 4 o words) := by
  apply (isReader pc rcx).bind
  rintro y ⟨ip,regs,ram⟩
  apply (writer (ip.trans (ite_eq_right (by decide))) (by rw [regs]; exact rcx)).bind
  rintro z ⟨pc',regs',ram'⟩
  have cert := putWriter pc' (by rw [regs',regs]; exact row)
    (by rw [ram',ram]; exact arg) hp (j := j)
  rw [ram',ram] at cert
  apply cert.weaken
  intro t h
  refine ⟨h.pc,?_,.pipe 8 (.inr ⟨rfl,rfl⟩) hp h.ram⟩
  rw [← regs,← regs']
  exact h.keep.mono (by intro k hk; simp at hk ⊢; omega)

theorem resolve (pc : x.pc = kindTarget v) (row : x.regs[0] = BitVec.ofNat 64 (3*j.val))
    (rcx : x.regs[1] = v.setWidth 64) (arg : memLoad x.ram (fileField j 8) 32 = o)
    (valid : ValidObject v.toNat o.toNat) (sp : x.regs[4] = s) (rbp : x.regs[5] = bp)
    (st : Room s 16) (hw : words ≤ 0x40000) (inv : RamfsInv words x.ram) :
    Cert (releaseCost x.ram s bp v o) x (Resolved x s bp v o words) := by
  rcases valid with ⟨fileKind,bound,-⟩ | ⟨pipeKind,bound⟩
  · have which : v = 1 ∨ v = 2 := by
      rcases fileKind with eq | eq
      · exact .inl (BitVec.eq_of_toNat_eq eq)
      · exact .inr (BitVec.eq_of_toNat_eq eq)
    have target : kindTarget v = 0x20225b := which.elim
      (fun eq => eq.symm ▸ tag_file) (fun eq => eq.symm ▸ tag_dir)
    have cost : releaseCost x.ram s bp v o = inodeCost x.ram s bp o.toNat := by
      rcases which with rfl | rfl <;> simp [releaseCost]
    rw [cost]
    apply (putInode (pc.trans target) row arg bound sp rbp st hw inv).weaken
    intro y h
    exact ⟨h.pc,h.keep,.inode which bound h.ram h.effect⟩
  · rcases pipeKind with eq | eq
    · have e : v = 3 := BitVec.eq_of_toNat_eq eq
      subst v
      exact resolveReader (pc.trans tag_read) row rcx arg bound
    · have e : v = 4 := BitVec.eq_of_toNat_eq eq
      subst v
      exact resolveWriter (pc.trans tag_write) row rcx arg bound

end Kernel.Proofs.Direct.SlotModel.FsRecovery.Close
