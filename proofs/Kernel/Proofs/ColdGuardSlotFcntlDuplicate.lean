import Kernel.Proofs.ColdGuardSlotFcntlTransfer

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Fcntl
open X86 X86.Helpers X86.Machine X86Proofs X86Proofs.Refine Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees Kernel.Proofs.KernelObjects.FdPipe
open Kernel.Proofs.Direct.SlotModel.WordCompare.Alloc (cell cell_nat)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {x a b z : View} {p : Fin 16} {ret dst s : Addr}

def spills (x : View) (dst : Addr) : Ram :=
  saves (x.regs[4]-56) { x with regs := Vector.set x.regs 0 dst }

def dupRam (x : View) (p : Fin 16) (dst : Addr) : Ram :=
  let n := file x.ram p x.regs[6]
  put (counted (spills x dst) n) p dst n (copiedFlag (flags x.ram p x.regs[6]) x.regs[2])

theorem spills_eq (ax : x.regs[0] = dst) :
    spills x dst = saves (x.regs[4]-56) x := by
  simp [spills,saves,ax]

theorem dupRam_eq (p : Fin 16) (dst : Addr) (keep : KeepsRegs [0,1,8] x.regs a.regs)
    (same : a.ram = x.ram) : dupRam a p dst = dupRam x p dst := by
  have equal : spills a dst = spills x dst := by
    simp [spills,saves,same,keep 4 (by decide) (by decide),keep 5 (by decide) (by decide),
      keep 3 (by decide) (by decide),keep 12 (by decide) (by decide),keep 13 (by decide) (by decide),
      keep 14 (by decide) (by decide),keep 15 (by decide) (by decide)]
  simp only [dupRam,same,equal,keep 6 (by decide) (by decide),keep 2 (by decide) (by decide)]

theorem restored_regs (start : Saved s x a) (h : Copied a p dst b) (out : Restored s ret x b z) :
    KeepsRegs [0,1,4,8] x.regs z.regs := by
  intro j hj free
  by_cases bx : j = 3
  · subst j; exact out.bx
  by_cases bp : j = 5
  · subst j; exact out.bp
  by_cases i12 : j = 12
  · subst j; exact out.r12
  by_cases i13 : j = 13
  · subst j; exact out.r13
  by_cases i14 : j = 14
  · subst j; exact out.r14
  by_cases i15 : j = 15
  · subst j; exact out.r15
  simp at free
  exact (out.keep j hj (by simp; omega)).trans ((h.regs j hj (by simp; omega)).trans
    (start.keep j hj (by simp; omega)))

theorem duplicate (pc : x.pc = 0x202f6d) (arg : x.regs[7] = procAddr p)
    (small : x.regs[6].toNat < 32) (ok : Valid (file x.ram p x.regs[6]))
    (ax : x.regs[0] = dst) (bound : dst.toNat < 32) (empty : file x.ram p dst = 0)
    (stack : Stack x.regs[4]) (low : ret.toNat < 2^30) (word : memLoad x.ram x.regs[4] 64 = ret) :
    Cert 33 x (Returned x ret dst (dupRam x p dst)) := by
  let s := x.regs[4]-56
  have sp : x.regs[4] = s+56 := (BitVec.sub_add_cancel _ _).symm
  refine (save pc sp stack.area).bind (m := 25) ?_
  intro a start
  have fd := start.keep 6 (by decide) (by decide)
  have valid : Valid (file a.ram p a.regs[6]) := by
    rw [start.ram,fd,saves_file stack.area stack.lower x p small]
    exact ok
  have free : file a.ram p dst = 0 := by
    rw [start.ram,saves_file stack.area stack.lower x p bound,empty]
  refine (copy start.pc ((start.keep 7 (by decide) (by decide)).trans arg) (fd.symm ▸ small)
    valid ((start.keep 0 (by decide) (by decide)).trans ax) bound free).bind (m := 8) ?_
  intro b h
  have same : b.ram = dupRam x p dst := by
    rw [h.ram,start.ram,fd,start.keep 2 (by decide) (by decide)]
    simp only [s,copied,dupRam,spills_eq ax,saves_file stack.area stack.lower x p small,
      saves_flags stack.area stack.lower x p small]
  have words : Words s ret x b.ram := by
    rw [same,dupRam,spills_eq ax]
    exact Words.copy stack.area stack.lower (by rw [← sp]; exact word) p bound ok _
  refine (restore h.pc ((h.regs 4 (by decide) (by decide)).trans start.sp)
    stack.area low words).weaken ?_
  intro z out
  refine ⟨out.pc,?_,?_,restored_regs start h out,out.ram.trans same⟩
  · rw [out.sp,sp,BitVec.add_assoc]; rfl
  · exact (out.keep 0 (by decide) (by decide)).trans ((h.regs 0 (by decide) (by decide)).trans
      ((start.keep 0 (by decide) (by decide)).trans ax))

end Kernel.Proofs.Direct.SlotModel.FsRun.Fcntl
