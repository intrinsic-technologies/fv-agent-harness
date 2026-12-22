import Kernel.Proofs.RandomRunBlockInit
import Kernel.Proofs.RandomRunLoadAdd
import Kernel.Proofs.RandomRunOutputSites

namespace Kernel.Proofs.Direct.RandomRun
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3200000

def outsideOutput (p : Addr) := ¬ Window 0x123fea0 64 p

def feedWord (m : Ram) (i : Nat) : BitVec 32 :=
  memLoad m (0x123fdc0 + bump (4*i)) 32 + memLoad m (0x123fe10 + bump (4*i)) 32

structure OutputLoop (x : View) (i : Nat) (y : View) : Prop where
  pc : y.pc = if i = 16 then 0x206ba7 else 0x206b90
  index : y.regs[0] = bump i
  dest : y.regs[2] = 0x123fea0
  sp : y.regs[4] = 0x123fdc0
  bp : y.regs[5] = 0x123fe90
  words : ∀ j, j < i → memLoad y.ram (0x123fea0 + bump (4*j)) 32 = feedWord x.ram j
  frame : Frame outsideOutput x.ram y.ram

variable {x y : View} {i : Nat}

theorem outputNumber (hi : i < 16) :
    (0x123fea0 + bump (4*i)).toNat = 0x123fea0 + 4*i :=
  addr_sum 0x123fea0 (4*i) (by simp; omega)

theorem feedStable (f : Frame outsideOutput x.ram y.ram) (hi : i < 16) :
    feedWord y.ram i = feedWord x.ram i := by
  have a : (0x123fdc0 + bump (4*i)).toNat = 0x123fdc0 + 4*i :=
    addr_sum 0x123fdc0 (4*i) (by simp; omega)
  have b : (0x123fe10 + bump (4*i)).toNat = 0x123fe10 + 4*i :=
    addr_sum 0x123fe10 (4*i) (by simp; omega)
  unfold feedWord
  congr 1 <;> apply f.load <;>
    refine ⟨by omega, by omega, fun p lo up => ?_⟩ <;>
    unfold outsideOutput Window <;> omega

theorem outputWord (hi : i < 16) (h : OutputLoop x i y) :
    Cert 6 y (OutputLoop x (i+1)) := by
  have pc : y.pc = 0x206b90 := h.pc.trans (ite_eq_right (by omega))
  have a : (0x123fe90 : Addr) + bump (4*i) + 0xffffffffffffff30#64 =
      0x123fdc0 + bump (4*i) := atDisp _ _ _
  have b : (0x123fe90 : Addr) + bump (4*i) + 0xffffffffffffff80#64 =
      0x123fe10 + bump (4*i) := atDisp _ _ _
  have first : Inside Inputs (0x123fdc0 + bump (4*i)) 4 := by direct_guard [bump]
  have second : Inside Inputs (0x123fe10 + bump (4*i)) 4 := by direct_guard [bump]
  have dst : Inside Workspace (0x123fea0 + bump (4*i)) 4 := by direct_guard [bump]
  have num := outputNumber hi
  apply Cert.atPc pc
  direct_step ip206b90
  · rw [h.index,h.bp,shiftTwo,a]; exact first
  reg_step ip206b97 with [addLoad32]
  · rw [h.index,h.bp,shiftTwo,b]; exact second
  direct_step ip206b9b
  · rw [h.dest,h.index,shiftTwo]; exact dst
  reg_step ip206b9e with [h.index,bump_next]
  direct_step ip206ba1
  direct_jcc ip206ba5 to 0x206b90 else 0x206ba7
  apply Cert.done
  simp only [h.bp,h.dest,shiftTwo,a,b]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · exact bump_branch (limit := 16) (i+1) hi (by decide) 0x206b90 0x206ba7
  · simp
  · simp [h.dest]
  · simp [h.sp]
  · simp [h.bp]
  · intro j hj
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl|lt
    · rw [read_back _ _ _ (by decide) (by decide)]
      exact feedStable h.frame hi
    · have prev := outputNumber (Nat.lt_trans lt hi)
      rw [read_past _ _ _ _ _ (by unfold Separate; omega)]
      exact h.words j lt
  · refine Frame.afterWrite _ _ _ h.frame (by omega) ?_
    intro p hp lo up
    exact hp (by unfold Window; omega)

structure Produced (x y : View) : Prop where
  pc : y.pc = 0x206bae
  sp : y.regs[4] = 0x123fe68
  words : ∀ j, j < 16 → memLoad y.ram (0x123fea0 + bump (4*j)) 32 = feedWord x.ram j
  frame : Frame outsideOutput x.ram y.ram

theorem outputEnd (h : OutputLoop x 16 y) : Cert 1 y (Produced x) := by
  have pc : y.pc = 0x206ba7 := h.pc
  apply Cert.atPc pc
  random_output_pop [h.sp]
  apply Cert.done
  refine ⟨rfl,?_,h.words,h.frame⟩
  simp

theorem output (pc : x.pc = 0x206b90) (idx : x.regs[0] = 0)
    (dst : x.regs[2] = 0x123fea0) (sp : x.regs[4] = 0x123fdc0) (bp : x.regs[5] = 0x123fe90) :
    Cert 97 x (Produced x) := by
  have start : OutputLoop x 0 x := ⟨pc,idx,dst,sp,bp,fun j hj => by omega,Frame.refl _⟩
  exact (Cert.iterate (cost := 6) (limit := 16) (OutputLoop x)
    (fun hi h => outputWord hi h) 16 rfl start).bind fun _ h => outputEnd h

end Kernel.Proofs.Direct.RandomRun
