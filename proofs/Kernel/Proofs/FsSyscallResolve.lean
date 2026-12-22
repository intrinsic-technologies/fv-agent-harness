import Kernel.Proofs.FsSyscallInodeLeaves
import Kernel.Proofs.FsRecoveryPutRelease
import Kernel.Proofs.FsSyscallPutCounts

namespace Kernel.Proofs.Registry.PC.Journal
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
registry_journal SlotModel.FsRecovery.Close.isReader
registry_journal SlotModel.FsRecovery.Close.writer
end Kernel.Proofs.Registry.PC.Journal

namespace Kernel.Proofs.Direct.SlotModel.FsRecovery.Close
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.KernelObjects.FdPipe Kernel.Proofs.KernelObjects.FdPipe.Linked
open Kernel.Proofs.KernelObjects.Ramfs (RamfsInv)
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 8192

variable {x : View} {v o : BitVec 32} {j : Fin 128} {words : Nat} {s bp : Addr}
  {U : Fin 4 → Prop}

theorem resolveReaderAvoid (pc : x.pc = 0x20221d) (row : x.regs[0] = BitVec.ofNat 64 (3*j.val))
    (rcx : x.regs[1] = (3#32).setWidth 64) (arg : memLoad x.ram (fileField j 8) 32 = o)
    (hp : o.toNat < 16) (keep : ∀ q, U q → UsedAt (pipeMemory x.ram o.toNat 4) q) :
    Kernel.Proofs.Registry.PC.Avoid.Cert (ReleaseP U) (2 + readerCost x.ram o.toNat) x
      (Resolved x s bp 3 o words) := by
  apply (ReleaseP.ofJournal (U := U)
    (Kernel.Proofs.Registry.PC.Journal.Checked.SlotModel.FsRecovery.Close.isReader pc rcx)).bind
  rintro y ⟨ip,regs,ram⟩
  have cert := putReaderAvoid (U := U) (ip.trans (ite_eq_left rfl))
    (by rw [regs]; exact row) (by rw [ram]; exact arg) hp (j := j) (by rw [ram]; exact keep)
  rw [ram] at cert
  apply cert.weaken
  intro z h
  refine ⟨h.pc,?_,.pipe 4 (.inl ⟨rfl,rfl⟩) hp h.ram⟩
  rw [← regs]
  exact h.keep.mono (by intro k hk; simp at hk ⊢; omega)

theorem resolveWriterAvoid (pc : x.pc = 0x20221d) (row : x.regs[0] = BitVec.ofNat 64 (3*j.val))
    (rcx : x.regs[1] = (4#32).setWidth 64) (arg : memLoad x.ram (fileField j 8) 32 = o)
    (hp : o.toNat < 16) (keep : ∀ q, U q → UsedAt (pipeMemory x.ram o.toNat 8) q) :
    Kernel.Proofs.Registry.PC.Avoid.Cert (ReleaseP U) (2 + (2 + writerCost x.ram o.toNat)) x
      (Resolved x s bp 4 o words) := by
  apply (ReleaseP.ofJournal (U := U)
    (Kernel.Proofs.Registry.PC.Journal.Checked.SlotModel.FsRecovery.Close.isReader pc rcx)).bind
  rintro y ⟨ip,regs,ram⟩
  apply (ReleaseP.ofJournal (U := U)
    (Kernel.Proofs.Registry.PC.Journal.Checked.SlotModel.FsRecovery.Close.writer
      (ip.trans (ite_eq_right (by decide))) (by rw [regs]; exact rcx))).bind
  rintro z ⟨pc',regs',ram'⟩
  have cert := putWriterAvoid (U := U) pc' (by rw [regs',regs]; exact row)
    (by rw [ram',ram]; exact arg) hp (j := j) (by rw [ram',ram]; exact keep)
  rw [ram',ram] at cert
  apply cert.weaken
  intro t h
  refine ⟨h.pc,?_,.pipe 8 (.inr ⟨rfl,rfl⟩) hp h.ram⟩
  rw [← regs,← regs']
  exact h.keep.mono (by intro k hk; simp at hk ⊢; omega)

theorem resolveAvoid (pc : x.pc = kindTarget v) (row : x.regs[0] = BitVec.ofNat 64 (3*j.val))
    (rcx : x.regs[1] = v.setWidth 64) (arg : memLoad x.ram (fileField j 8) 32 = o)
    (valid : ValidObject v.toNat o.toNat) (sp : x.regs[4] = s) (rbp : x.regs[5] = bp)
    (st : Room s 16) (hw : words ≤ 0x40000) (inv : RamfsInv words x.ram)
    (keep : ∀ q, U q → UsedAt (releaseMemory x.ram s bp v o) q) :
    Kernel.Proofs.Registry.PC.Avoid.Cert (ReleaseP U) (releaseCost x.ram s bp v o) x
      (Resolved x s bp v o words) := by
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
    apply (ReleaseP.ofJournal (U := U)
      (Kernel.Proofs.Registry.PC.Journal.Checked.SlotModel.FsRecovery.Close.putInode
        (pc.trans target) row arg bound sp rbp st hw inv)).weaken
    intro y h
    exact ⟨h.pc,h.keep,.inode which bound h.ram h.effect⟩
  · rcases pipeKind with eq | eq
    · have e : v = 3 := BitVec.eq_of_toNat_eq eq
      subst v
      exact resolveReaderAvoid (pc.trans tag_read) row rcx arg bound
        (by simpa [releaseMemory] using keep)
    · have e : v = 4 := BitVec.eq_of_toNat_eq eq
      subst v
      exact resolveWriterAvoid (pc.trans tag_write) row rcx arg bound
        (by simpa [releaseMemory] using keep)

end Kernel.Proofs.Direct.SlotModel.FsRecovery.Close
