import Kernel.Proofs.FsRecoverySysCloseFrame

namespace Kernel.Proofs.Direct.SlotModel.FsRecovery.SysClose
open X86.Machine X86Proofs X86Proofs.Refine Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees.Transport
open Kernel.Proofs.KernelObjects.FdPipe Kernel.Proofs.KernelObjects.Ramfs
open Kernel.Proofs.Direct.FsRecovery (descriptor_nat same_entry)
open Kernel.Proofs.Direct.FsRecovery.Inode (saved)
open Kernel.Proofs.Direct.FsRun (Balanced Ends RuntimeTables poolWords)
open Kernel.Proofs.Direct.SlotModel.FsRecovery.Close
set_option autoImplicit false
set_option maxHeartbeats 340000
set_option maxRecDepth 8192
local notation "lm" => KernelLinkMap.pinned

variable {m n : Ram} {i q : Fin 16} {d f : Fin 32} {j : Fin 128}
  {s bp bx dest ksz : Addr} {words nk : Nat} {x y z : View}

def releaseCost (m : Ram) (i : Fin 16) (d : Fin 32) (s bp bx : Addr) :=
  5 + putCost (entryRam m i d s bp) (s-8-8) (s-8) bx (selected m i d)

structure Released (x : View) (i : Fin 16) (d : Fin 32) (s : Addr)
    (words : Nat) (y : View) : Prop where
  pc : y.pc = 0x202b1d
  sp : y.regs[4] = s-8
  keep : KeepsRegs [0,1,2,4,5,6,7] x.regs y.regs
  effect : Effect x.ram i d s x.regs[5] x.regs[3] words y.ram

theorem invoke (v : Valid words x.ram) (hw : words ≤ 0x40000) (st : Room s 56)
    (nz : handle x.ram i d ≠ 0) (h : Cleared x i d y) (c : Called y s (selected x.ram i d) z) :
    Cert (putCost (entryRam x.ram i d s x.regs[5]) (s-8-8) (s-8) x.regs[3] (selected x.ram i d))
      z (Released x i d s words) := by
  have bx := (c.keep 3 (by decide) (by decide)).trans (h.keep 3 (by decide) (by decide))
  have ram : z.ram = entryRam x.ram i d s x.regs[5] := by
    rw [c.ram,h.ram,h.keep 5 (by decide) (by decide)]
    rfl
  have tables : FdTables z.ram := by
    rw [ram]
    exact (entry_tables st _ _ _ _).1 v.tables
  have inv : RamfsInv words z.ram := by
    rw [ram]
    exact entry_inv st v.inv i d _
  have live : (openFile z.ram (selected x.ram i d)).refs ≠ 0 := by
    rw [ram,same_file (entry_objects st _ _ _ _)]
    exact balanced_live v.bal (index_handle v.tables nz)
  have ret : memLoad z.ram (s-8-8) 64 = 0x202b1d := by
    rw [ram]
    exact (pair_words st _ _).2
  have run := ofile_put live tables hw inv (nested st) (by decide : (0x202b1d : Addr).toNat < 2^30)
    c.pc c.sp c.arg ret
  rw [ram,c.bp,bx] at run
  apply run.weaken
  intro u hu
  refine ⟨hu.pc,hu.sp.trans (BitVec.sub_add_cancel _ _),?_,nz,?_⟩
  · intro k hk free
    simp at free
    exact (hu.keep k hk (by simp; omega)).trans
      ((c.keep k hk (by simp; omega)).trans (h.keep k hk (by simp; omega)))
  · have e := hu.effect
    rw [ram,c.bp,bx] at e
    exact e

end Kernel.Proofs.Direct.SlotModel.FsRecovery.SysClose
