import Kernel.Proofs.WordCompareOpenOfileEffects

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Open.Ofile
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.KernelObjects.FdPipe
open Kernel.Proofs.KernelObjects.Ramfs (inodeAddr)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 380000

variable {x y z : View} {i : Nat} {r : Option Nat}

def finishCost : Option Nat → Nat
  | none => 1
  | some _ => 13

def cost (m : Ram) :=
  8 + (scanCost m 0 128 + (finishCost (firstUnused m 0 128) + 2))

structure AtPop (x : View) (i : Nat) (r : Option Nat) (y : View) : Prop where
  pc : y.pc = 0x2021dc
  ax : y.regs[0] = value r
  sp : y.regs[4] = 0x123fec0
  regs : KeepsRegs [0,1,4,5,8,9,10,11] x.regs y.regs
  effects : Effects x i r y.ram

structure Post (x : View) (i : Nat) (r : Option Nat) (y : View) : Prop where
  pc : y.pc = 0x203e75
  ax : y.regs[0] = value r
  sp : y.regs[4] = 0x123fed0
  regs : KeepsRegs [0,1,4,8,9,10,11] x.regs y.regs
  effects : Effects x i r y.ram

theorem exhausted (pc : x.pc = 0x2021d5) :
    Cert 1 x (fun y => y.pc = 0x2021dc ∧ y.regs = Vector.set x.regs 0 (-24) ∧
      y.ram = x.ram) := by
  apply Cert.atPc pc
  slot_step ip2021d5 with []
  exact .done ⟨rfl,rfl,rfl⟩

theorem prepare (hi : i < 256) (start : Entry x i y) (found : Found y r z) :
    Cert (finishCost r) z (fun u => u.pc = 0x2021dc ∧
      u.regs = Vector.set z.regs 0 (value r) ∧ Effects x i r u.ram) := by
  have ram := found.ram.trans start.ram
  cases r with
  | none =>
    apply (exhausted found.path).weaken
    rintro u ⟨pc,regs,m⟩
    exact ⟨pc,regs,m.trans ram,fun _ e => nomatch e⟩
  | some j =>
    have kind : z.regs[1] = 0 ∨ z.regs[1] = 1 := by
      rw [found.keep 1 (by decide) (by decide)]
      exact start.kind
    have refAddr := (found.keep 8 (by decide) (by decide)).trans start.refAddr
    have same : args z = args x := by
      unfold args
      rw [found.keep 7 (by decide) (by decide),found.keep 6 (by decide) (by decide),
        found.keep 2 (by decide) (by decide),start.keep 7 (by decide) (by decide),
        start.keep 6 (by decide) (by decide),start.keep 2 (by decide) (by decide)]
    apply (install hi kind refAddr found.path).weaken
    rintro u ⟨pc,regs,m⟩
    refine ⟨pc,regs,?_,?_⟩
    · rw [m,same,ram]; rfl
    · intro k eq
      obtain rfl := Option.some.inj eq
      obtain ⟨_,hj,_,_,_,free⟩ := found.path
      rw [ram,readPush x hj] at free
      exact ⟨hj,free⟩

theorem finish (hi : i < 256) (start : Entry x i y) (found : Found y r z) :
    Cert (finishCost r) z (AtPop x i r) := by
  apply (prepare hi start found).weaken
  rintro u ⟨pc,regs,effects⟩
  refine ⟨pc,by simp [regs],?_,?_,effects⟩
  · simpa [regs] using (found.keep 4 (by decide) (by decide)).trans start.sp
  · intro k hk free
    have nz : 0 ≠ k := fun eq => free (by simp [eq])
    have keep : k ∉ [9,10,11] := by simp at free; simp; omega
    simpa [regs,nz] using (found.keep k hk keep).trans (start.keep k hk free)

theorem leave (hi : i < 256) (ret : memLoad x.ram 0x123fec8 64 = 0x203e75)
    (s : AtPop x i r y) : Cert 2 y (Post x i r) := by
  obtain ⟨old,back⟩ := s.effects.stackWords hi
  apply Cert.atPc s.pc
  slot_step ip2021dc with [s.sp]
  · slot_guard [s.sp]
  refine Cert.retTo ip2021dd 0x203e75 (by decide) rfl ?_ ?_ ?_
  all_goals try direct_normalize
  · slot_guard []
  · exact back.trans ret
  apply Cert.done
  refine ⟨rfl,by simp [s.ax],by simp,?_,s.effects⟩
  intro k hk free
  by_cases bp : k = 5
  · subst k; simpa using old
  have keep : k ∉ [0,1,4,5,8,9,10,11] := by simp at free; simp; omega
  have ne : 4 ≠ k := fun e => free (by simp [e])
  simpa [ne,Ne.symm bp] using s.regs k hk keep

end Kernel.Proofs.Direct.SlotModel.FsRun.Open.Ofile
