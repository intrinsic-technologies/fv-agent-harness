import Kernel.Proofs.FsRecoveryCloseEffect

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

open Kernel.Proofs.KernelObjects.FdPipe
variable {m : Ram} {words : Nat} {y : View}

def releaseSteps (m : Ram) (execOnly : Bool) (s bp : Addr) (i : Fin 16) (d : Fin 32) :=
  if handle m i d = 0 then 0 else
    callCost (clear m i d) execOnly s bp (proc lm i) (fileIndex (handle m i d))

def cellCost (m : Ram) (execOnly : Bool) (s bp : Addr) (i : Fin 16) (d : Fin 32) :=
  (if execOnly then 2 else 0) +
    (if skip execOnly m i d then 0 else 5 + releaseSteps m execOnly s bp i d)

structure Cell (x : View) (execOnly : Bool) (s bp : Addr) (i : Fin 16)
    (d : Fin 32) (words : Nat) (y : View) : Prop where
  pc : y.pc = nextPc execOnly
  keep : KeepsRegs [0,1,2,6,7] x.regs y.regs
  effect : CellEffect x.ram execOnly s bp i d words y.ram

theorem release_cell (v : Valid words x.ram) (hw : words ≤ 0x40000)
    (sp : x.regs[4] = s) (st : Room s 48) (rbp : x.regs[5] = bp)
    (ptr : x.regs[3] = proc lm i) (test : ¬ skip execOnly x.ram i d)
    (h : Cleared x execOnly i d y) :
    Cert (releaseSteps x.ram execOnly s bp i d) y (Cell x execOnly s bp i d words) := by
  have keep : KeepsRegs [0,1,2,6,7] x.regs y.regs :=
    h.keep.mono (by simp)
  unfold releaseSteps
  by_cases zero : handle x.ram i d = 0
  · rw [ite_eq_left zero]
    apply Cert.done
    refine ⟨h.pc.trans (ite_eq_left zero),keep,?_⟩
    rw [h.ram]
    exact .empty test zero
  rw [ite_eq_right zero]
  have slot := index_handle v.tables zero
  have live : (openFile y.ram (fileIndex (handle x.ram i d))).refs ≠ 0 := by
    rw [h.ram,same_file (clear_objects x.ram i d)]
    exact balanced_live v.bal slot
  have tables : FdTables y.ram := by
    rw [h.ram]
    exact (clear_tables x.ram i d).1 v.tables
  have cert := loop_put (h.pc.trans (ite_eq_right zero))
    ((keep 4 (by decide) (by decide)).trans sp) st
    ((keep 5 (by decide) (by decide)).trans rbp)
    ((keep 3 (by decide) (by decide)).trans ptr)
    h.arg slot live tables hw (by rw [h.ram]; exact clear_inv v.inv i d)
  rw [h.ram] at cert
  apply cert.weaken
  intro z hz
  refine ⟨hz.pc,keep.trans hz.keep,.put test zero ?_⟩
  have effect := hz.effect
  rw [h.ram] at effect
  exact effect

theorem cell (v : Valid words x.ram) (hw : words ≤ 0x40000)
    (sp : x.regs[4] = s) (st : Room s 48) (rbp : x.regs[5] = bp)
    (pc : x.pc = loopPc execOnly) (ptr : x.regs[3] = proc lm i)
    (idx : x.regs[14] = BitVec.ofNat 64 d.val) :
    Cert (cellCost x.ram execOnly s bp i d) x (Cell x execOnly s bp i d words) := by
  unfold cellCost
  apply (select pc ptr idx).bind
  rintro y ⟨ip,regs,ram⟩
  by_cases test : skip execOnly x.ram i d
  · rw [ite_eq_left test] at ip ⊢
    apply Cert.done
    refine ⟨ip,?_,?_⟩
    · rw [regs]; exact .refl _ _
    · rw [ram]; exact .kept test
  rw [ite_eq_right test] at ip ⊢
  apply (clear_body (i := i) (d := d) ip (by rw [regs,ptr]) (by rw [regs,idx])).bind
  intro z h
  have cleared : Cleared x execOnly i d z := by
    refine ⟨?_,?_,?_,?_⟩
    · rw [← ram]; exact h.pc
    · rw [← ram]; exact h.arg
    · rw [← regs]; exact h.keep
    · rw [← ram]; exact h.ram
  exact release_cell v hw sp st rbp ptr test cleared

end Kernel.Proofs.Direct.SlotModel.FsRecovery.Close
