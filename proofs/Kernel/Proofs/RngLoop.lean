import Kernel.Proofs.RngMemory
import Kernel.Proofs.RngEntry

namespace Kernel.Proofs.Direct.Rng
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

structure Loop (rs : Regs) (m : Ram) (seed : Seed) (i : Nat) (x : View) : Prop where
  pc : x.pc = nextPc i
  index : x.regs[0] = offset i
  last : ∀ k, i = k+1 → x.regs[1] = (dword m k).setWidth 64
  key : x.regs[3] = rs[7]
  sp : x.regs[4] = 0x123ffd0
  bp : x.regs[5] = 0x123ffd0
  ptr : x.regs[7] = 0x801000
  rest : passthrough rs x.regs
  flags : ∃ f : StatusFlags, x.flags = f.store 2
  final : i = 8 → x.flags = 0x46
  source : seeded seed x.ram
  data : copied seed i x.ram
  frame : Frame (Outside i) m x.ram

variable {rs : Regs} {m m' : Ram} {seed : Seed} {i : Nat} {x : View}

theorem Loop.start (h : AtLoop rs m x) (s : seeded seed (stack m rs)) :
    Loop rs (stack m rs) seed 0 x := by
  refine ⟨h.pc,h.index,fun _ he => by omega,h.key,h.sp,h.bp,h.seed,h.rest,h.flags,
    fun he => by omega,h.memory.symm ▸ s,?_,?_⟩
  · intro j hj; omega
  · rw [h.memory]; exact Frame.refl _

theorem cmp_equal : (cmpSpec 32#64 32#64).store 2 = 0x46 := by decide +kernel

theorem Loop.preserve (h : Loop rs m seed i x) (hi : i < 8) :
    Loop rs m seed (i+1) (iteration x.regs x.ram x.flags i) := by
  have frame := copy_preserves h.frame hi
  obtain ⟨f,hf⟩ := h.flags
  have flag : (iteration x.regs x.ram x.flags i).flags = (cmpSpec (offset (i+1)) 32).store 2 := by
    change (cmpSpec _ _).store x.flags = _
    rw [hf,Form.overwrite]
  refine ⟨rfl,?_,?_,?_,?_,?_,?_,?_,⟨_,flag⟩,?_,?_,copy_grows hi h.source h.data,frame⟩
  · simp [iteration,updated]
  · intro k hk
    have hki : k = i := by omega
    subst k
    simp [iteration,updated,dword_eq h.frame (by omega) hi]
  · simp [iteration,updated,h.key]
  · simp [iteration,updated,h.sp]
  · simp [iteration,updated,h.bp]
  · simp [iteration,updated,h.ptr]
  · intro j hj a b c d e f
    simp [iteration,updated,Ne.symm a,Ne.symm b]
    exact h.rest j hj a b c d e f
  · intro he
    rw [flag,he]
    exact cmp_equal
  · apply Bytes.frame h.source (copy_frame _ hi) (by decide)
    intro p hp
    unfold Window at *; omega

theorem Loop.step (h : Loop rs m seed i x) (hi : i < 8) :
    Cert 5 x (Loop rs m seed (i+1)) := by
  have pc : x.pc = 0x2067b0 := h.pc.trans (by simp [nextPc,Nat.ne_of_lt hi])
  have eq : (⟨0x2067b0,x.regs,x.flags,x.ram⟩ : View) = x := by rw [← pc]
  have s := cycle x.regs x.ram x.flags h.ptr i hi h.index
  rw [eq] at s
  exact s.weaken fun _ e => e.symm ▸ h.preserve hi

theorem Loop.run (left : Nat) (le : i+left = 8) (h : Loop rs m seed i x) :
    Cert (5*left) x (Loop rs m seed 8) := by
  induction left generalizing i x with
  | zero =>
    have he : i = 8 := by omega
    exact .done (he ▸ h)
  | succ k ih =>
    rw [Nat.mul_succ,Nat.add_comm]
    exact (h.step (by omega)).bind fun _ next => ih (by omega) next

end Kernel.Proofs.Direct.Rng
