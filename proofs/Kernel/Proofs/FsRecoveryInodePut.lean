import Kernel.Proofs.FsRecoveryInodeEffects

namespace Kernel.Proofs.Direct.FsRecovery.Inode
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.KernelObjects.Ramfs Kernel.Proofs.KernelTables.RuntimeInode.Release
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

variable {x y : View} {i words : Nat} {s dest : Addr}

structure Exit (x : View) (s dest : Addr) (i words : Nat) (y : View) : Prop where
  pc : y.pc = dest
  sp : y.regs[4] = s+8
  regs : KeepsRegs [0,1,2,4,6,7] x.regs y.regs
  effects : Effects words i x.ram s x.regs[5] y.ram

theorem finish (hi : i < 256) (st : Stack s) (low : dest.toNat < 2^30)
    (ret : memLoad x.ram s 64 = dest)
    (pc : y.pc = 0x203307 ∨ y.pc = 0x20337e) (sp : y.regs[4] = s-8)
    (keep : KeepsRegs [0,1,2,4,5,6,7] x.regs y.regs)
    (h : Effects words i x.ram s x.regs[5] y.ram) :
    Cert 2 y (Exit x s dest i words) := by
  obtain ⟨old,back⟩ := h.stack hi st
  apply (leave st low pc sp old (back.trans ret)).weaken
  intro z hz
  refine ⟨hz.pc,hz.sp,?_,?_⟩
  · intro j hj free
    by_cases eq : j = 5
    · subst j; exact hz.saved
    · simp at free
      exact (hz.keep j hj (by simp; omega)).trans (keep j hj (by simp; omega))
  · rw [hz.ram]
    exact h

theorem early (hi : i < 256) (inv : RamfsInv words x.ram) (st : Stack s)
    (low : dest.toNat < 2^30) (ret : memLoad x.ram s 64 = dest)
    (pc : y.pc = 0x203307) (sp : y.regs[4] = s-8)
    (keep : KeepsRegs [0,1,2,4,5,6,7] x.regs y.regs)
    (ram : y.ram = saved x.ram s x.regs[5])
    (stop : ¬ Ready (saved x.ram s x.regs[5]) i) :
    Cert 2 y (Exit x s dest i words) := by
  apply finish hi st low ret (.inl pc) sp keep
  rw [ram]
  exact intact st inv stop

def freeCost (m : Ram) (i : Nat) := 2 + (scanCost m i 2048 + (4 + 2))

theorem free (hi : i < 256) (hw : words ≤ 0x40000) (inv : RamfsInv words x.ram)
    (st : Stack s) (low : dest.toNat < 2^30) (ret : memLoad x.ram s 64 = dest)
    (pc : y.pc = 0x203312) (sp : y.regs[4] = s-8)
    (base : y.regs[0] = BitVec.ofNat 64 (8296*i)) (ptr : y.regs[2] = inodeAddr i)
    (keep : KeepsRegs [0,1,2,4,5,6,7] x.regs y.regs)
    (ram : y.ram = saved x.ram s x.regs[5])
    (ready : Ready (saved x.ram s x.regs[5]) i) :
    Cert (freeCost x.ram i) y (Exit x s dest i words) := by
  unfold freeCost
  apply (beginScan pc).bind
  rintro z ⟨ip,zero,keepz,ramz⟩
  have start := ramz.trans ram
  have init : Scan words x.ram i 0 z.ram z.ram := by
    rw [start]
    exact saved_scan hi hw st inv _
  have b := (keepz 0 (by decide) (by decide)).trans base
  apply (scanLoop hi hw b ip zero init 2048 (by decide)).bind
  intro t ht
  have pc' : t.pc = 0x20335b := ht.pc
  have p := (keepz 2 (by decide) (by decide)).trans ptr
  apply (header hi pc' ((ht.keep 0 (by decide) (by decide)).trans b)
    ((ht.keep 2 (by decide) (by decide)).trans p)).bind
  rintro u ⟨leavePc,regs,out⟩
  apply finish hi st low ret (.inr leavePc)
  · rw [regs]
    exact (ht.keep 4 (by decide) (by decide)).trans ((keepz 4 (by decide) (by decide)).trans sp)
  · rw [regs]
    exact (keep.trans (keepz.mono (by simp))).trans
      (ht.keep.mono (by intro j hj; simp at hj ⊢; omega))
  · rw [out]
    have scan := ht.scan
    rw [start] at scan
    exact released hi hw st ready scan

def cost (m : Ram) (s bp : Addr) (i : Nat) :=
  let n := saved m s bp
  4 + (if i = 0 then 2 else
    5 + (if inoId n i = 0 then 2 else
      2 + (if inoNlink n i = 0 then
        2 + (if inoRefs n i = 0 then freeCost m i else 2)
      else 2)))

theorem ramfs_inode_put (hi : i < 256) (hw : words ≤ 0x40000) (inv : RamfsInv words x.ram)
    (st : Stack s) (low : dest.toNat < 2^30)
    (pc : x.pc = 0x2032e0) (sp : x.regs[4] = s)
    (arg : x.regs[7].setWidth 32 = BitVec.ofNat 32 i) (ret : memLoad x.ram s 64 = dest) :
    Cert (cost x.ram s x.regs[5] i) x (Exit x s dest i words) := by
  simp only [cost]
  apply (enter hi st pc sp arg).bind
  intro y hy
  have keep := hy.keep.mono (d := [0,1,2,4,5,6,7]) (by intro j hj; simp at hj ⊢; omega)
  by_cases zero : i = 0
  · rw [ite_eq_left zero]
    exact early hi inv st low ret (hy.pc.trans (ite_eq_left zero)) hy.sp keep hy.ram
      (fun h => h.1 zero)
  rw [ite_eq_right zero]
  have arg' : y.regs[7].setWidth 32 = BitVec.ofNat 32 i := by
    rw [hy.keep 7 (by decide) (by decide),arg]
  apply (identify hi (hy.pc.trans (ite_eq_right zero)) arg').bind
  intro z hz
  have keep' := keep.trans (hz.keep.mono (by intro j hj; simp at hj ⊢; omega))
  have sp' := (hz.keep 4 (by decide) (by decide)).trans hy.sp
  have ram := hz.ram.trans hy.ram
  have idpc := hz.pc
  rw [hy.ram] at idpc
  by_cases unallocated : inoId (saved x.ram s x.regs[5]) i = 0
  · rw [ite_eq_left unallocated]
    exact early hi inv st low ret (idpc.trans (ite_eq_left unallocated)) sp' keep' ram
      (fun h => h.2.1 unallocated)
  rw [ite_eq_right unallocated]
  apply (links hi (idpc.trans (ite_eq_right unallocated)) hz.base).bind
  rintro t ⟨lpc,lregs,lram⟩
  rw [ram] at lpc
  have memt := lram.trans ram
  by_cases unlinked : inoNlink (saved x.ram s x.regs[5]) i = 0
  case neg =>
    rw [ite_eq_right unlinked]
    exact early hi inv st low ret (lpc.trans (ite_eq_right unlinked))
      (by rw [lregs]; exact sp') (by rw [lregs]; exact keep') memt (fun h => unlinked h.2.2.1)
  rw [ite_eq_left unlinked]
  apply (refs hi (lpc.trans (ite_eq_left unlinked)) (by rw [lregs]; exact hz.base)).bind
  rintro u ⟨rpc,rregs,rram⟩
  rw [memt] at rpc
  have memu := rram.trans memt
  have regs := rregs.trans lregs
  by_cases unused : inoRefs (saved x.ram s x.regs[5]) i = 0
  · rw [ite_eq_left unused]
    exact free hi hw inv st low ret (rpc.trans (ite_eq_left unused))
      (by rw [regs]; exact sp') (by rw [regs]; exact hz.base) (by rw [regs]; exact hz.ptr)
      (by rw [regs]; exact keep') memu ⟨zero,unallocated,unlinked,unused⟩
  · rw [ite_eq_right unused]
    exact early hi inv st low ret (rpc.trans (ite_eq_right unused))
      (by rw [regs]; exact sp') (by rw [regs]; exact keep') memu (fun h => unused h.2.2.2)

end Kernel.Proofs.Direct.FsRecovery.Inode
