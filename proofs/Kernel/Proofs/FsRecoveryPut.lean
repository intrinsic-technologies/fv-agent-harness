import Kernel.Proofs.FsRecoveryPutPrepare

namespace Kernel.Proofs.Direct.SlotModel.FsRecovery.Close
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.KernelObjects.FdPipe Kernel.Proofs.KernelObjects.FdPipe.Linked
open Kernel.Proofs.KernelObjects.Ramfs (RamfsInv)
set_option autoImplicit false
set_option maxHeartbeats 350000
set_option maxRecDepth 8192

variable {m n : Ram} {x y : View} {words : Nat} {s bp bx dest : Addr} {j : Fin 128}

def lastCost (m : Ram) (s bp bx : Addr) (j : Fin 128) :=
  releaseCost (pushed m s bp bx j) (s-8-8-8) (s-8) (tag m j) (obj m j)

def putCost (m : Ram) (s bp bx : Addr) (j : Fin 128) :=
  9 + (if refs m j = 1 then 9 + (lastCost m s bp bx j + 5) else 1)

def putMemory (m : Ram) (s bp bx : Addr) (j : Fin 128) :=
  if refs m j = 1 then
    untag (releaseMemory (pushed m s bp bx j) (s-8-8-8) (s-8) (tag m j) (obj m j)) j
  else decremented m j

inductive PutEffect (m : Ram) (s bp bx : Addr) (j : Fin 128) (words : Nat) (n : Ram) : Prop where
  | shared (live : (openFile m j).refs ≠ 0) (more : refs m j ≠ 1) (ram : n = decremented m j)
  | last (one : refs m j = 1) (mid : Ram)
      (released : LastEffect m s bp bx j words mid) (ram : n = untag mid j)

theorem PutEffect.ram (h : PutEffect m s bp bx j words n) : n = putMemory m s bp bx j := by
  cases h with
  | shared _ more eq => rw [putMemory,ite_eq_right more,eq]
  | last one _ e eq => rw [putMemory,ite_eq_left one,eq,e.ram]

structure PutExit (x : View) (s dest : Addr) (j : Fin 128) (words : Nat) (y : View) : Prop where
  pc : y.pc = dest
  sp : y.regs[4] = s+8
  keep : KeepsRegs [0,1,2,4,6,7] x.regs y.regs
  effect : PutEffect x.ram s x.regs[5] x.regs[3] j words y.ram

theorem lastReturn {z : View} (one : refs x.ram j = 1) (st : Room s 40)
    (ret : memLoad x.ram s 64 = dest) (low : dest.toNat < 2^30)
    (p : Prepared x s j y)
    (r : Resolved y (s-8-8-8) (s-8) (tag x.ram j) (obj x.ram j) words z) :
    Cert 5 z (PutExit x s dest j words) := by
  have rel : LastEffect x.ram s x.regs[5] x.regs[3] j words z.ram := by
    have h := r.effect
    rw [p.ram] at h
    exact h
  obtain ⟨a,b,c⟩ := released_words st rel
  have ptr := (r.keep 3 (by decide) (by decide)).trans p.ptr
  have sp := (r.keep 4 (by decide) (by decide)).trans p.sp
  apply (epilogue r.pc ptr sp st a b (c.trans ret) low).weaken
  intro t ht
  refine ⟨ht.pc,ht.sp,?_,.last one z.ram rel ht.ram⟩
  intro k hk free
  by_cases bx : k = 3
  · subst k; exact ht.bxSaved
  by_cases bp : k = 5
  · subst k; exact ht.bpSaved
  simp at free
  exact (ht.keep k hk (by simp; omega)).trans
    ((r.keep k hk (by simp; omega)).trans (p.keep k hk (by simp; omega)))

theorem lastRelease (h : Prepared x s j y) (one : refs x.ram j = 1) (st : Room s 40)
    (ret : memLoad x.ram s 64 = dest) (low : dest.toNat < 2^30)
    (valid : ValidObject (tag x.ram j).toNat (obj x.ram j).toNat)
    (hw : words ≤ 0x40000) (inv : RamfsInv words x.ram) :
    Cert (lastCost x.ram s x.regs[5] x.regs[3] j + 5) y (PutExit x s dest j words) := by
  have arg : memLoad y.ram (fileField j 8) 32 = obj x.ram j := by
    rw [h.ram]
    exact pushed_load st _ _ _ _ 8 (by decide) (by decide)
  have inv' : RamfsInv words y.ram := by
    rw [h.ram]
    exact pushed_inv st inv _ _ _
  have cert := resolve h.pc h.row h.rcx arg valid h.sp h.bp st.after3 hw inv'
  rw [h.ram] at cert
  exact cert.bind fun _ r => lastReturn one st ret low h r

theorem ofile_put (live : (openFile x.ram j).refs ≠ 0) (tables : FdTables x.ram)
    (hw : words ≤ 0x40000) (inv : RamfsInv words x.ram) (st : Room s 40)
    (low : dest.toNat < 2^30) (pc : x.pc = 0x2021e0) (sp : x.regs[4] = s)
    (arg : x.regs[7].setWidth 32 = BitVec.ofNat 32 j.val) (ret : memLoad x.ram s 64 = dest) :
    Cert (putCost x.ram s x.regs[5] x.regs[3] j) x (PutExit x s dest j words) := by
  unfold putCost
  apply (dropRef pc arg live).bind
  intro y h
  by_cases one : refs x.ram j = 1
  · rw [ite_eq_left one]
    apply (prepare h one sp st).bind
    intro z hz
    exact lastRelease hz one st ret low (tables.objects j live) hw inv
  · rw [ite_eq_right one]
    apply (shared (st.inode (by decide)) sp ret low h one).weaken
    rintro z ⟨ip,rsp,keep,ram⟩
    exact ⟨ip,rsp,keep.mono (by intro k hk; simp at hk ⊢; omega),.shared live one ram⟩

end Kernel.Proofs.Direct.SlotModel.FsRecovery.Close
