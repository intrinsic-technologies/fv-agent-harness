import Kernel.Proofs.WordCompareInlineSites

namespace Kernel.Proofs.Direct.SlotModel.WordCompare.Alloc.Inline
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Guarantees
open Kernel.Proofs.KernelObjects.FdPipe
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 380000

structure Result (pc' : Addr) (dst : Fin 32) (changes : List Nat) (x : View)
    (v : Addr) (y : View) : Prop where
  pc : y.pc = pc'
  value : y.regs[dst.val] = v
  regs : KeepsRegs changes x.regs y.regs
  ram : y.ram = x.ram

variable {x y : View} {v : Addr}

theorem finishFirst (h : Exit first x v y) :
    Cert (if v = -24 then 1 else 0) y (Result 0x202d3c 0 [0] x v) := by
  have keep : KeepsRegs [0] x.regs y.regs := h.regs
  rcases h.path with ⟨ip,full⟩ | ⟨ip,ax,ok⟩
  · rw [ite_eq_left full]
    apply Cert.atPc ip
    refine .issue ip202d35 rfl trivial fun _ => .done ?_
    change Result 0x202d3c 0 [0] x v ⟨0x202d3c,Vector.set y.regs 0 (-24),y.flags,y.ram⟩
    refine ⟨rfl,?_,?_,h.ram⟩
    · change (Vector.set y.regs 0 (-24))[0] = v
      rw [Vector.getElem_set_self,full]
    · intro j hj free
      have ne : 0 ≠ j := fun e => free (by simp [e])
      simpa [ne] using keep j hj free
  · rw [ite_eq_right ok]
    exact .done ⟨ip,ax,keep,h.ram⟩

theorem finishSecond (h : Exit second x v y) (seed : x.regs[12] = -24) :
    Cert 1 y (Result 0x202d79 12 [1,12] x v) := by
  have keep : KeepsRegs [1] x.regs y.regs := h.regs
  rcases h.path with ⟨ip,full⟩ | ⟨ip,cx,_⟩
  · refine Cert.jump ip202d74 0x202d79 (by decide +kernel) (by decide) ip ?_
    refine .done ⟨rfl,(keep 12 (by decide) (by decide)).trans (seed.trans full.symm),?_,h.ram⟩
    exact keep.mono (by simp)
  · apply Cert.atPc ip
    refine .issue ip202d76 rfl trivial fun _ => .done ?_
    change Result 0x202d79 12 [1,12] x v ⟨0x202d79,Vector.set y.regs 12 y.regs[1],y.flags,y.ram⟩
    refine ⟨rfl,?_,?_,h.ram⟩
    · change (Vector.set y.regs 12 y.regs[1])[12] = v
      rw [Vector.getElem_set_self]
      exact cx
    · intro j hj free
      have ne : 12 ≠ j := fun e => free (by simp [e])
      have other : j ∉ [1] := by simp at free; simp [free]
      simpa [ne] using keep j hj other

theorem finishDup (h : Exit dup x v y) :
    Cert (if v = -24 then 2 else 1) y (Result 0x202f68 0 [0,1] x v) := by
  have keep : KeepsRegs [1] x.regs y.regs := h.regs
  have preserve (a : Addr) : KeepsRegs [0,1] x.regs (Vector.set y.regs 0 a) := by
    intro j hj free
    have ne : 0 ≠ j := fun e => free (by simp [e])
    have other : j ∉ [1] := by simp at free; simp [free]
    simpa [ne] using keep j hj other
  rcases h.path with ⟨ip,full⟩ | ⟨ip,cx,ok⟩
  · rw [ite_eq_left full]
    apply Cert.atPc ip
    refine .issue ip202f43 rfl trivial fun _ => ?_
    change Cert 1 ⟨0x202f4a,Vector.set y.regs 0 (-24),y.flags,y.ram⟩ _
    refine Cert.jump ip202f4a 0x202f68 (by decide +kernel) (by decide) rfl ?_
    refine .done ⟨rfl,?_,preserve _,h.ram⟩
    change (Vector.set y.regs 0 (-24))[0] = v
    rw [Vector.getElem_set_self,full]
  · rw [ite_eq_right ok]
    apply Cert.atPc ip
    refine .issue ip202f65 rfl trivial fun _ => .done ?_
    change Result 0x202f68 0 [0,1] x v ⟨0x202f68,Vector.set y.regs 0 y.regs[1],y.flags,y.ram⟩
    refine ⟨rfl,?_,preserve _,h.ram⟩
    change (Vector.set y.regs 0 y.regs[1])[0] = v
    rw [Vector.getElem_set_self]
    exact cx

def value (m : Ram) (p : Fin 16) (i : Nat) := firstFree m (procAddr p) i (32-i)

def firstCost (m : Ram) (p : Fin 16) :=
  work m p 0 32 + (if value m p 0 = -24 then 1 else 0)

def secondCost (m : Ram) (p : Fin 16) (i : Nat) := work m p i (32-i) + 1

def dupCost (m : Ram) (p : Fin 16) (i : Nat) :=
  work m p i (32-i) + (if value m p i = -24 then 2 else 1)

theorem pipeSecond (p : Fin 16) {i : Nat} (hi : i < 32) (pc : x.pc = 0x202d60)
    (arg : x.regs[14] = procAddr p) (idx : x.regs[1] = bump i) (seed : x.regs[12] = -24) :
    Cert (secondCost x.ram p i) x (Result 0x202d79 12 [1,12] x (value x.ram p i)) := by
  have ip : x.pc = second.pc i := by rw [Layout.pc,ite_eq_right (Nat.ne_of_lt hi)]; exact pc
  have loop := seek second probeSecond nextSecond (x := x) (p := p) (i := i) (32-i)
    (by omega) ip arg idx
  exact loop.bind (m := 1) fun _ h => finishSecond h seed

theorem fcntl (p : Fin 16) {i : Nat} (hi : i < 32) (pc : x.pc = 0x202f30)
    (arg : x.regs[7] = procAddr p) (idx : x.regs[1] = bump i) :
    Cert (dupCost x.ram p i) x (Result 0x202f68 0 [0,1] x (value x.ram p i)) := by
  have ip : x.pc = dup.pc i := by rw [Layout.pc,ite_eq_right (Nat.ne_of_lt hi)]; exact pc
  have loop := seek dup probeDup nextDup (x := x) (p := p) (i := i) (32-i)
    (by omega) ip arg idx
  exact loop.bind (m := if value x.ram p i = -24 then 2 else 1) fun _ h => finishDup h

end Kernel.Proofs.Direct.SlotModel.WordCompare.Alloc.Inline
