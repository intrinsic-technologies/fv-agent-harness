import Kernel.Proofs.FsRecoveryCloseSweep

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

structure Iteration (x : View) (execOnly : Bool) (s bp : Addr) (i : Fin 16)
    (words k : Nat) (y : View) : Prop where
  pc : y.pc = loopHead execOnly k
  idx : y.regs[14] = Direct.bump k
  keep : KeepsRegs [0,1,2,6,7,14] x.regs y.regs
  sweep : Sweep x.ram execOnly s bp i words k y.ram

theorem next_cell (v : Valid words x.ram) (hw : words ≤ 0x40000)
    (sp : x.regs[4] = s) (st : Room s 48) (rbp : x.regs[5] = bp)
    (ptr : x.regs[3] = proc lm i) (h : Iteration x execOnly s bp i words d.val y) :
    Cert (cellCost (sweepMemory x.ram execOnly s bp i d.val) execOnly s bp i d + 3)
      y (Iteration x execOnly s bp i words (d.val+1)) := by
  have pc : y.pc = loopPc execOnly := h.pc.trans (ite_eq_right (Nat.ne_of_lt d.isLt))
  have run := cell (d := d) (h.sweep.valid st v) hw
    ((h.keep 4 (by decide) (by decide)).trans sp) st
    ((h.keep 5 (by decide) (by decide)).trans rbp) pc
    ((h.keep 3 (by decide) (by decide)).trans ptr) h.idx
  rw [h.sweep.ram] at run
  apply run.bind
  intro z hz
  have idx := (hz.keep 14 (by decide) (by decide)).trans h.idx
  apply (advance (d := d) hz.pc idx).weaken
  intro t ht
  refine ⟨ht.pc,ht.idx,h.keep.trans ?_,?_⟩
  · intro k hk free
    simp at free
    exact (ht.keep k hk (by simp; omega)).trans (hz.keep k hk (by simp; omega))
  · rw [ht.ram]
    exact .step d.isLt h.sweep hz.effect

theorem sweep (v : Valid words x.ram) (hw : words ≤ 0x40000)
    (sp : x.regs[4] = s) (st : Room s 48) (rbp : x.regs[5] = bp)
    (pc : x.pc = loopPc execOnly) (ptr : x.regs[3] = proc lm i)
    (idx : x.regs[14] = 0) (k : Nat) (bound : k ≤ 32) :
    Cert (sweepCost x.ram execOnly s bp i k) x (Iteration x execOnly s bp i words k) := by
  induction k with
  | zero => exact .done ⟨pc,idx,.refl _ _,.zero⟩
  | succ k ih =>
    have hk : k < 32 := by omega
    rw [sweepCost,dite_eq_left hk]
    exact (ih (by omega)).bind fun _ prev =>
      next_cell (d := ⟨k,hk⟩) v hw sp st rbp ptr prev

end Kernel.Proofs.Direct.SlotModel.FsRecovery.Close
