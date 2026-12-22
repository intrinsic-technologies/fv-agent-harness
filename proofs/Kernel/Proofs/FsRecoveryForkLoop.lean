import Kernel.Proofs.FsRecoveryForkBody
import Kernel.Proofs.FsRecoveryForkEffects

namespace Kernel.Proofs.Direct.FsRecovery.Fork
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees.Transport
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

local notation "lm" => KernelLinkMap.pinned
variable {x y : View} {p c : Fin 16} {d : Fin 32}

def loopCost (m : Ram) (p : Fin 16) : Nat → Nat
  | 0 => 0
  | n+1 =>
    loopCost m p n + if h : n < 32 then bodyCost (entry m p ⟨n,h⟩) + 3 else 0

structure Iteration (x : View) (p c : Fin 16) (n : Nat) (y : View) : Prop where
  pc : y.pc = head n
  index : y.regs[0] = BitVec.ofNat 64 n
  regs : KeepsRegs [0,1] x.regs y.regs
  ram : y.ram = forkPrefix x.ram p c n

theorem next (diff : p ≠ c) (bound : Bounded x.ram p)
    (src : x.regs[6] = proc lm p) (dst : x.regs[7] = proc lm c)
    (iter : Iteration x p c d.val y) :
    Cert (bodyCost (entry x.ram p d) + 3) y (Iteration x p c (d.val+1)) := by
  have pc : y.pc = 0x208644 := iter.pc.trans (ite_eq_right (Nat.ne_of_lt d.isLt))
  have src' := (iter.regs 6 (by decide) (by decide)).trans src
  have dst' := (iter.regs 7 (by decide) (by decide)).trans dst
  have eq : entry y.ram p d = entry x.ram p d := by
    rw [iter.ram,(fork_prefix diff bound d.val (by omega)).2,ite_eq_right (fun h => diff h.1)]
  have b : number (entry y.ram p d) ≤ 128 := by rw [eq]; exact bound d
  have update := body diff b pc iter.index src' dst'
  rw [eq] at update
  apply update.bind
  intro z hz
  have index := (hz.regs 0 (by decide) (by decide)).trans iter.index
  apply (advance (d := d) hz.pc index).weaken
  intro t ht
  refine ⟨ht.pc,ht.index,iter.regs.trans ?_,?_⟩
  · exact (hz.regs.mono (d := [0,1]) (by simp)).trans (ht.regs.mono (by simp))
  · rw [ht.ram,hz.ram,iter.ram,forkPrefix,dite_eq_left d.isLt]

theorem loop (diff : p ≠ c) (bound : Bounded x.ram p)
    (pc : x.pc = 0x208644) (index : x.regs[0] = 0)
    (src : x.regs[6] = proc lm p) (dst : x.regs[7] = proc lm c)
    (n : Nat) (hn : n ≤ 32) :
    Cert (loopCost x.ram p n) x (Iteration x p c n) := by
  induction n with
  | zero => exact .done ⟨pc,index,.refl _ _,rfl⟩
  | succ n ih =>
    have lt : n < 32 := by omega
    rw [loopCost,dite_eq_left lt]
    exact (ih (by omega)).bind fun _ prev => next (d := ⟨n,lt⟩) diff bound src dst prev

theorem saved_words (diff : p ≠ c) (bound : Bounded x.ram p)
    (ret : memLoad x.ram 0x123fee8 64 = 0x2015b7) :
    memLoad (output x.ram x.regs[5] p c) 0x123fee0 64 = x.regs[5] ∧
    memLoad (output x.ram x.regs[5] p c) 0x123fee8 64 = 0x2015b7 := by
  have hf := (fork_copy diff (stack_bound bound x.regs[5])).1
  have keep (a : Addr) (lo : 0x212960 ≤ a.toNat) (hi : a.toNat + 8 ≤ 2^30) :
      memLoad (output x.ram x.regs[5] p c) a 64 = memLoad (stack x.ram x.regs[5]) a 64 :=
    hf.load ⟨hi, by omega,fun _ ge _ => fixed_high _ (by omega)⟩
  rw [keep _ (by decide) (by decide),keep 0x123fee8 (by decide) (by decide)]
  unfold stack
  rw [word64_at,read_past _ _ _ _ _ (by decide)]
  exact ⟨rfl,ret⟩

def cost (m : Ram) (bp : Addr) (p : Fin 16) := 3 + (1 + (loopCost (stack m bp) p 32 + 2))

structure Exit (x : View) (p c : Fin 16) (y : View) : Prop where
  pc : y.pc = 0x2015b7
  sp : y.regs[4] = 0x123fef0
  regs : KeepsRegs [0,1,4] x.regs y.regs
  ram : y.ram = output x.ram x.regs[5] p c

theorem fd_fork_copy (diff : p ≠ c) (bound : Bounded x.ram p)
    (pc : x.pc = 0x208620) (sp : x.regs[4] = 0x123fee8)
    (src : x.regs[6] = proc lm p) (dst : x.regs[7] = proc lm c)
    (ret : memLoad x.ram 0x123fee8 64 = 0x2015b7) :
    Cert (cost x.ram x.regs[5] p) x (Exit x p c) := by
  unfold cost
  apply (enter pc sp).bind
  intro y hy
  rw [Nat.add_comm 1]
  refine Cert.jump ip208626 0x208644 (by decide +kernel) (by decide) hy.pc ?_
  have b : Bounded y.ram p := by rw [hy.ram]; exact stack_bound bound _
  have s := (hy.regs 6 (by decide) (by decide)).trans src
  have t := (hy.regs 7 (by decide) (by decide)).trans dst
  have walk := loop (x := {y with pc := 0x208644}) diff b rfl hy.index s t 32 (by decide)
  have mem : y.ram = stack x.ram x.regs[5] := hy.ram
  rw [← mem]
  apply walk.bind
  intro z hz
  have stack' := (hz.regs 4 (by decide) (by decide)).trans hy.stack
  have effect : z.ram = output x.ram x.regs[5] p c := by
    exact hz.ram.trans (congrArg (fun m => forkPrefix m p c 32) mem)
  obtain ⟨old,back⟩ := saved_words diff bound ret
  rw [← effect] at old back
  apply (leave hz.pc stack' old back).weaken
  intro u hu
  refine ⟨hu.pc,hu.sp,?_,hu.ram.trans effect⟩
  intro j hj free
  by_cases eq : j = 5
  · subst j
    exact hu.saved
  · simp at free
    exact (hu.regs j hj (by simp; omega)).trans
      ((hz.regs j hj (by simp; omega)).trans (hy.regs j hj (by simp; omega)))

end Kernel.Proofs.Direct.FsRecovery.Fork
