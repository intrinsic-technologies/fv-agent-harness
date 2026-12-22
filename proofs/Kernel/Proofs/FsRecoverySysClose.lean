import Kernel.Proofs.FsRecoverySysCloseRelease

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

def cost (x : View) (i : Fin 16) (s : Addr) :=
  lookupCost x + if result x i = 0 then
    6 + (releaseCost x.ram i (index x) s x.regs[5] x.regs[3] + 3)
  else 1

def output (x : View) (i : Fin 16) (s : Addr) :=
  if result x i = 0 then
    putMemory (entryRam x.ram i (index x) s x.regs[5]) (s-8-8) (s-8) x.regs[3]
      (selected x.ram i (index x))
  else x.ram

structure Exit (x : View) (i : Fin 16) (s dest : Addr) (words : Nat) (y : View) : Prop where
  pc : y.pc = dest
  sp : y.regs[4] = s+8
  ax : y.regs[0] = result x i
  keep : KeepsRegs [0,1,2,4,6,7] x.regs y.regs
  effect : if result x i = 0 then Effect x.ram i (index x) s x.regs[5] x.regs[3] words y.ram
           else y.ram = x.ram

theorem Exit.ram (h : Exit x i s dest words y) : y.ram = output x i s := by
  have e := h.effect
  unfold output
  split
  next ok => rw [ite_eq_left ok] at e; exact e.put.ram
  next bad => rw [ite_eq_right bad] at e; exact e

theorem finish (st : Room s 56) (low : dest.toNat < 2^30)
    (ret : memLoad x.ram s 64 = dest) (ok : result x i = 0)
    (r : Released x i (index x) s words y) :
    Cert 3 y (Exit x i s dest words) := by
  obtain ⟨word,back⟩ := r.effect.savedWords st
  apply (restore r.pc r.sp st word (back.trans ret) low).weaken
  intro u h
  refine ⟨h.pc,h.sp,h.ax.trans ok.symm,?_,?_⟩
  · intro k hk free
    by_cases bp : k = 5
    · subst k; exact h.bpSaved
    simp at free
    exact (h.keep k hk (by simp; omega)).trans (r.keep k hk (by simp; omega))
  · rw [ite_eq_left ok,h.ram]
    exact r.effect

theorem invalid (st : Room s 56) (low : dest.toNat < 2^30)
    (sp : x.regs[4] = s) (ret : memLoad x.ram s 64 = dest)
    (h : Checked x (target (result x i)) (result x i) y) (bad : result x i ≠ 0) :
    Cert 1 y (Exit x i s dest words) := by
  have ip := h.pc.trans (ite_eq_right bad)
  have err := failed bad
  apply (reject ip ((h.keep 4 (by decide) (by decide)).trans sp) st
    (h.ax.trans err) (by rw [h.ram]; exact ret) low).weaken
  intro u g
  refine ⟨g.pc,g.sp,g.ax.trans err.symm,?_,?_⟩
  · intro k hk free
    by_cases bp : k = 5
    · subst k; exact g.bpSaved.trans (h.keep 5 (by decide) (by decide))
    simp at free
    exact (g.keep k hk (by simp; omega)).trans (h.keep k hk (by simp; omega))
  · rw [ite_eq_right bad,g.ram,h.ram]

end Kernel.Proofs.Direct.SlotModel.FsRecovery.SysClose
