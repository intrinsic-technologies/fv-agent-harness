import Kernel.Proofs.FsRecoveryInodeOutput

namespace Kernel.Proofs.Direct.SlotModel.FsRecovery.Inode
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.KernelObjects.Ramfs Kernel.Proofs.KernelTables.RuntimeInode.Release
open Kernel.Proofs.Direct.FsRecovery.Inode
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 380000

variable {x y : View} {i words : Nat} {s dest : Addr}

local instance (m : Ram) (k : Nat) : Decidable (Ready m k) := by
  unfold Ready
  infer_instance

def output (m : Ram) (s bp : Addr) (i : Nat) :=
  let n := saved m s bp
  if Ready n i then clearSlot (walk n i 2048) i else n

theorem finish_exact (hi : i < 256) (st : Stack s) (low : dest.toNat < 2^30)
    (ret : memLoad x.ram s 64 = dest)
    (pc : y.pc = 0x20337e) (sp : y.regs[4] = s-8)
    (keep : KeepsRegs [0,1,2,4,5,6,7] x.regs y.regs)
    (h : Effects words i x.ram s x.regs[5] y.ram) :
    Cert 2 y (fun z => Exit x s dest i words z ∧ z.ram = y.ram) := by
  obtain ⟨old,back⟩ := h.stack hi st
  apply (leave st low (.inr pc) sp old (back.trans ret)).weaken
  intro z hz
  refine ⟨⟨hz.pc,hz.sp,?_,?_⟩,hz.ram⟩
  · intro j hj free
    by_cases eq : j = 5
    · subst j; exact hz.saved
    · simp at free
      exact (hz.keep j hj (by simp; omega)).trans (keep j hj (by simp; omega))
  · rw [hz.ram]
    exact h

theorem free_exact (hi : i < 256) (hw : words ≤ 0x40000) (inv : RamfsInv words x.ram)
    (st : Stack s) (low : dest.toNat < 2^30) (ret : memLoad x.ram s 64 = dest)
    (pc : y.pc = 0x203312) (sp : y.regs[4] = s-8)
    (base : y.regs[0] = BitVec.ofNat 64 (8296*i)) (ptr : y.regs[2] = inodeAddr i)
    (keep : KeepsRegs [0,1,2,4,5,6,7] x.regs y.regs)
    (ram : y.ram = saved x.ram s x.regs[5])
    (ready : Ready (saved x.ram s x.regs[5]) i) :
    Cert (freeCost x.ram i) y (fun z => Exit x s dest i words z ∧
      z.ram = output x.ram s x.regs[5] i) := by
  unfold freeCost
  apply (beginScan pc).bind
  rintro z ⟨ip,zero,keepz,ramz⟩
  have start := ramz.trans ram
  have init : Scan words x.ram i 0 z.ram z.ram := by
    rw [start]
    exact saved_scan hi hw st inv _
  have b := (keepz 0 (by decide) (by decide)).trans base
  apply (walk_cert hi hw b ip zero init 2048 (by decide)).bind
  rintro t ⟨ht,walked⟩
  have pc' : t.pc = 0x20335b := ht.pc
  have p := (keepz 2 (by decide) (by decide)).trans ptr
  apply (header hi pc' ((ht.keep 0 (by decide) (by decide)).trans b)
    ((ht.keep 2 (by decide) (by decide)).trans p)).bind
  rintro u ⟨leavePc,regs,out⟩
  have effect : Effects words i x.ram s x.regs[5] u.ram := by
    rw [out]
    have scan := ht.scan
    rw [start] at scan
    exact released hi hw st ready scan
  have sp' : u.regs[4] = s-8 := by
    rw [regs]
    exact (ht.keep 4 (by decide) (by decide)).trans ((keepz 4 (by decide) (by decide)).trans sp)
  have kept : KeepsRegs [0,1,2,4,5,6,7] x.regs u.regs := by
    rw [regs]
    exact (keep.trans (keepz.mono (by simp))).trans
      (ht.keep.mono (by intro j hj; simp at hj ⊢; omega))
  apply (finish_exact hi st low ret leavePc sp' kept effect).weaken
  rintro v ⟨hv,eq⟩
  refine ⟨hv,?_⟩
  rw [eq,out,walked,start]
  simp only [output,ite_eq_left ready]

theorem ramfs_inode_put_exact (hi : i < 256) (hw : words ≤ 0x40000) (inv : RamfsInv words x.ram)
    (st : Stack s) (low : dest.toNat < 2^30)
    (pc : x.pc = 0x2032e0) (sp : x.regs[4] = s)
    (arg : x.regs[7].setWidth 32 = BitVec.ofNat 32 i) (ret : memLoad x.ram s 64 = dest) :
    Cert (cost x.ram s x.regs[5] i) x
      (fun z => Exit x s dest i words z ∧ z.ram = output x.ram s x.regs[5] i) := by
  by_cases ready : Ready (saved x.ram s x.regs[5]) i
  case neg =>
    apply (ramfs_inode_put hi hw inv st low pc sp arg ret).weaken
    intro y hy
    refine ⟨hy,?_⟩
    simp only [output,ite_eq_right ready]
    exact hy.effects.intact ready
  obtain ⟨zero,unallocated,unlinked,unused⟩ := ready
  simp only [cost,ite_eq_right zero,ite_eq_right unallocated,ite_eq_left unlinked,ite_eq_left unused]
  apply (enter hi st pc sp arg).bind
  intro y hy
  have keep := hy.keep.mono (d := [0,1,2,4,5,6,7]) (by intro j hj; simp at hj ⊢; omega)
  have arg' : y.regs[7].setWidth 32 = BitVec.ofNat 32 i := by
    rw [hy.keep 7 (by decide) (by decide),arg]
  apply (identify hi (hy.pc.trans (ite_eq_right zero)) arg').bind
  intro z hz
  have keep' := keep.trans (hz.keep.mono (by intro j hj; simp at hj ⊢; omega))
  have sp' := (hz.keep 4 (by decide) (by decide)).trans hy.sp
  have ram := hz.ram.trans hy.ram
  have idpc := hz.pc
  rw [hy.ram] at idpc
  apply (links hi (idpc.trans (ite_eq_right unallocated)) hz.base).bind
  rintro t ⟨lpc,lregs,lram⟩
  rw [ram] at lpc
  have memt := lram.trans ram
  apply (refs hi (lpc.trans (ite_eq_left unlinked)) (by rw [lregs]; exact hz.base)).bind
  rintro u ⟨rpc,rregs,rram⟩
  rw [memt] at rpc
  have regs := rregs.trans lregs
  exact free_exact hi hw inv st low ret (rpc.trans (ite_eq_left unused))
    (by rw [regs]; exact sp') (by rw [regs]; exact hz.base) (by rw [regs]; exact hz.ptr)
    (by rw [regs]; exact keep') (rram.trans memt) ⟨zero,unallocated,unlinked,unused⟩

end Kernel.Proofs.Direct.SlotModel.FsRecovery.Inode
