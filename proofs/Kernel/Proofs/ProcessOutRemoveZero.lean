import Kernel.Proofs.ProcessOutRemoveSurvive
import Kernel.Proofs.ProcessOutRemoveInode

namespace Kernel.Proofs.Direct.ProcessOutside
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.KernelObjects.Ramfs Kernel.Proofs.Direct.FsRecovery.Inode
open Kernel.Proofs.Direct.LoaderBoundary (AvoidCert)
open Kernel.Proofs.Direct.SlotModel.FsRecovery.Inode (output)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

local instance (m : Ram) (k : Nat) : Decidable (Ready m k) := by
  unfold Ready
  infer_instance

private theorem zeroGeneration {x : View} {i words : Nat} {s dest : Addr}
    (hi : i < 256) (inv : RamfsInv words x.ram) (st : Stack s) (low : dest.toNat < 2^30)
    (pc : x.pc = 0x2032e0) (sp : x.regs[4] = s)
    (arg : x.regs[7].setWidth 32 = BitVec.ofNat 32 i) (ret : memLoad x.ram s 64 = dest)
    (root : i ≠ 0) (empty : inoId x.ram i = 0) :
    PutJournal.Cert (cost x.ram s x.regs[5] i) x
      (fun z => Exit x s dest i words z ∧ z.ram = output x.ram s x.regs[5] i) := by
  have unallocated := (PutKeptIntact.savedId hi st x.ram x.regs[5]).trans empty
  have stop : ¬ Ready (saved x.ram s x.regs[5]) i := fun h => h.2.1 unallocated
  simp only [cost,ite_eq_right root,ite_eq_left unallocated]
  refine AvoidCert.bind (PutJournal.Checked.SlotModel.FsRecovery.Inode.enter hi st pc sp arg)
    (k := 5+2) ?_
  intro y hy
  have keep := hy.keep.mono (d := [0,1,2,4,5,6,7]) (by intro j hj; simp at hj ⊢; omega)
  have arg' : y.regs[7].setWidth 32 = BitVec.ofNat 32 i := by
    rw [hy.keep 7 (by decide) (by decide),arg]
  refine AvoidCert.bind (PutJournal.Checked.SlotModel.FsRecovery.Inode.identify hi
    (hy.pc.trans (ite_eq_right root)) arg') (k := 2) ?_
  intro z hz
  have keep' := keep.trans (hz.keep.mono (by intro j hj; simp at hj ⊢; omega))
  have sp' := (hz.keep 4 (by decide) (by decide)).trans hy.sp
  have ram := hz.ram.trans hy.ram
  have idpc := hz.pc
  rw [hy.ram] at idpc
  apply (PutJournal.Checked.SlotModel.FsRecovery.Inode.early hi inv st low ret
    (idpc.trans (ite_eq_left unallocated)) sp' keep' ram stop).weaken
  intro u hu
  refine ⟨hu,?_⟩
  simp only [output,ite_eq_right stop]
  exact hu.effects.intact stop

theorem inodePutIntact : InodePutIntact := by
  intro x i words s dest hi hw inv st low pc sp arg ret
  by_cases root : i = 0
  · apply (inodePutRefs hi hw inv st low pc sp arg ret).mono
    rintro p (old | ⟨table,_⟩)
    · exact old
    · exact .inl (.inr ⟨table,.inr (.inr (.inr root))⟩)
  by_cases empty : inoId x.ram i = 0
  · apply (zeroGeneration hi inv st low pc sp arg ret root empty).mono
    rintro p ((base | ⟨table,_⟩) | ⟨table,_⟩)
    · exact base.imp_right And.left
    · exact .inr table
    · exact .inr table
  · apply (inodePutRefs hi hw inv st low pc sp arg ret).mono
    rintro p (old | ⟨_,bad⟩)
    · exact old
    · exact (empty bad).elim

end Kernel.Proofs.Direct.ProcessOutside
