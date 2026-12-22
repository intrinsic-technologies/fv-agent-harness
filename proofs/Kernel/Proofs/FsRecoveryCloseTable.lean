import Kernel.Proofs.FsRecoveryCloseLoop
import Kernel.Proofs.FsRecoveryCloseResult

namespace Kernel.Proofs.Direct.SlotModel.FsRecovery.Close
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees.Transport
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxHeartbeats 380000
set_option maxRecDepth 8192
local notation "lm" => KernelLinkMap.pinned

variable {x : View} {i : Fin 16} {d : Fin 32} {execOnly : Bool}
  {s bp bx r14 dest : Addr}

variable {y : View} {words : Nat}

def cost (x : View) (execOnly : Bool) (s : Addr) (i : Fin 16) :=
  7 + (sweepCost (save3 x.ram s x.regs[5] x.regs[14] x.regs[3]) execOnly
    (s-8-8-8) (s-8) i 32 + 4)

def output (x : View) (execOnly : Bool) (s : Addr) (i : Fin 16) :=
  sweepMemory (save3 x.ram s x.regs[5] x.regs[14] x.regs[3]) execOnly
    (s-8-8-8) (s-8) i 32

structure Exit (x : View) (execOnly : Bool) (s dest : Addr) (i : Fin 16)
    (words : Nat) (y : View) : Prop where
  pc : y.pc = dest
  sp : y.regs[4] = s+8
  keep : KeepsRegs [0,1,2,4,6,7] x.regs y.regs
  effect : Result x.ram execOnly s x.regs[5] x.regs[14] x.regs[3] i words y.ram

theorem Exit.ram (h : Exit x execOnly s dest i words y) :
    y.ram = output x execOnly s i := h.effect.sweep.ram

theorem finish {z : View} (st : Room s 72) (ret : memLoad x.ram s 64 = dest)
    (low : dest.toNat < 2^30) (h : Entered x execOnly i s y)
    (run : Iteration y execOnly (s-8-8-8) (s-8) i words 32 z) :
    Cert 4 z (Exit x execOnly s dest i words) := by
  have result : Result x.ram execOnly s x.regs[5] x.regs[14] x.regs[3] i words z.ram := by
    constructor
    rw [← h.ram]
    exact run.sweep
  obtain ⟨oldBP,oldIdx,oldBX,back⟩ := result.savedWords st
  have pc : z.pc = endPc execOnly := run.pc.trans (ite_eq_left rfl)
  have sp := (run.keep 4 (by decide) (by decide)).trans h.sp
  apply (leave pc sp st oldBP oldIdx oldBX (back.trans ret) low).weaken
  intro u hu
  refine ⟨hu.pc,hu.sp,?_,by rw [hu.ram]; exact result⟩
  intro k hk free
  by_cases isBP : k = 5
  · subst k; exact hu.bpSaved
  by_cases isIdx : k = 14
  · subst k; exact hu.idxSaved
  by_cases isBX : k = 3
  · subst k; exact hu.bxSaved
  simp at free
  exact (hu.keep k hk (by simp; omega)).trans
    ((run.keep k hk (by simp; omega)).trans (h.keep k hk (by simp; omega)))

theorem close_table (v : Valid words x.ram) (hw : words ≤ 0x40000) (st : Room s 72)
    (low : dest.toNat < 2^30) (pc : x.pc = startPc execOnly)
    (sp : x.regs[4] = s) (arg : x.regs[7] = proc lm i) (ret : memLoad x.ram s 64 = dest) :
    Cert (cost x execOnly s i) x (Exit x execOnly s dest i words) := by
  unfold cost
  apply (enter pc arg sp st).bind
  intro y h
  have valid : Valid words y.ram := by rw [h.ram]; exact v.save st _ _ _
  have run := sweep valid hw h.sp st.loop h.bp h.pc h.ptr h.idx 32 (by decide)
  rw [h.ram] at run
  exact run.bind fun _ step => finish st ret low h step

theorem fd_close_all (v : Valid words x.ram) (hw : words ≤ 0x40000) (st : Room s 72)
    (low : dest.toNat < 2^30) (pc : x.pc = 0x2022c0)
    (sp : x.regs[4] = s) (arg : x.regs[7] = proc lm i) (ret : memLoad x.ram s 64 = dest) :
    Cert (cost x false s i) x (Exit x false s dest i words) :=
  close_table (execOnly := false) v hw st low pc sp arg ret

end Kernel.Proofs.Direct.SlotModel.FsRecovery.Close
