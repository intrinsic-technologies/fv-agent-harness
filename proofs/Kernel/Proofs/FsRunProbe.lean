import Kernel.Proofs.FsRunPipeSites
import Kernel.Proofs.FsRunBootPipes
import Kernel.Proofs.Loop

namespace Kernel.Proofs.Direct.FsRun.Create
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Transport
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2100000

def delta (p : Nat) : Addr := bump (0x1018*p)

def used (m : Ram) (p : Nat) := memLoad m (pipeAddr lm p) 32

structure Probe (x : View) (i : Nat) (y : View) : Prop where
  pc : y.pc = if i = 16 then 0x202512 else 0x20243b
  index : y.regs[9] = bump i
  rest : KeepsRegs [9,10,11] x.regs y.regs
  ram : y.ram = x.ram

structure Tested (x : View) (i : Nat) (y : View) : Prop where
  pc : y.pc = if used x.ram i = 0 then 0x20244e else 0x20242e
  index : y.regs[9] = bump i
  word : y.regs[10] = (used x.ram i).setWidth 64
  offset : y.regs[11] = delta i
  rest : KeepsRegs [9,10,11] x.regs y.regs
  ram : y.ram = x.ram

variable {x y : View} {i p : Nat}

theorem scale_pipe (i : Nat) : bump i * 0x1018#64 = delta i := by
  rw [BitVec.mul_comm]
  exact (BitVec.ofNat_mul 0x1018 i).symm

theorem pipe_address (i : Nat) : delta i + 0x212960#64 = pipeAddr lm i := by
  rw [BitVec.add_comm]
  exact bump_add 0x212960 (0x1018*i)

theorem pipe_safe (hi : i < 16) : Inside Inputs (pipeAddr lm i) 4 := by
  have := pipe_nat hi
  exact ⟨by omega,by omega,fun b l u => .inl (.inl ⟨by omega,by omega⟩)⟩

theorem test32_branch (af : Bool) (v : BitVec 32) (nz z : Addr) :
    (if condHolds 5 (testSpec af v v) then nz else z) = (if v = 0 then z else nz) := by
  change (if (!(v &&& v == 0)) then nz else z) = _
  rw [BitVec.and_self]
  by_cases eq : v = 0
  · subst v
    rfl
  · rw [beq_eq_false_iff_ne.mpr eq,ite_eq_right eq]
    rfl

theorem probe (hi : i < 16) (h : Probe x i y) : Cert 4 y (Tested x i) := by
  have pc : y.pc = 0x20243b := h.pc.trans (ite_eq_right (Nat.ne_of_lt hi))
  apply Cert.atPc pc
  extra_step ip20243b with [h.index,scale_pipe]
  reg_step ip202442 with [RandomRun.load32X,pipe_address]
  · exact pipe_safe hi
  reg_step ip202449 with [PrepMap.test32X,pipe_address,h.ram]
  direct_jcc ip20244c to 0x20242e else 0x20244e
  apply Cert.done
  refine ⟨?_,?_,?_,?_,?_,rfl⟩
  · exact test32_branch _ (used x.ram i) _ _
  · simp [h.index]
  · simp [used]
  · simp
  · intro j hj free
    have a : 10 ≠ j := fun eq => free (by simp [eq])
    have b : 11 ≠ j := fun eq => free (by simp [eq])
    simpa [a,b] using h.rest j hj free

theorem next_pipe (hi : i < 16) :
    (if condHolds 4 (cmpSpec (bump (i+1)) 16) then 0x202512#64 else 0x20243b#64) =
    (if i+1 = 16 then 0x202512#64 else 0x20243b#64) := by
  have eq : bump (i+1) = 16 ↔ i+1 = 16 := by
    rw [bump,addr_eq,addr_nat (by omega)]
    rfl
  simp only [condHolds_4,cmpSpec_ZF,beq_iff_eq,eq]

theorem miss (hi : i < 16) (h : Tested x i y) (busy : used x.ram i ≠ 0) :
    Cert 3 y (Probe x (i+1)) := by
  have pc : y.pc = 0x20242e := h.pc.trans (ite_eq_right busy)
  apply Cert.atPc pc
  reg_step ip20242e with [h.index,bump_next]
  direct_step ip202431
  direct_jcc32 ip202435 to 0x202512 else 0x20243b
  apply Cert.done
  refine ⟨next_pipe hi,?_,?_,h.ram⟩
  · simp
  · intro j hj free
    have ne : 9 ≠ j := fun eq => free (by simp [eq])
    simpa [ne] using h.rest j hj free

theorem skip_busy (pc : x.pc = 0x20243b) (zero : x.regs[9] = 0)
    (hi : p ≤ 16) (busy : ∀ i, i < p → used x.ram i ≠ 0) :
    Cert (7*p) x (Probe x p) := by
  refine Cert.iterate (Probe x) ?_ (i := 0) p (by omega)
    ⟨by rw [pc]; rfl,zero,KeepsRegs.refl _ _,rfl⟩
  intro i y small h
  exact (probe (by omega) h).bind (m := 3) (fun _ t => miss (by omega) t (busy i small))

theorem pipe_found (pc : x.pc = 0x20243b) (zero : x.regs[9] = 0)
    (hi : p < 16) (busy : ∀ i, i < p → used x.ram i ≠ 0) (free : used x.ram p = 0) :
    Cert (7*p+4) x (fun z => z.pc = 0x20244e ∧ z.regs[9] = bump p ∧
      z.regs[10] = 0 ∧ z.regs[11] = delta p ∧ KeepsRegs [9,10,11] x.regs z.regs ∧
      z.ram = x.ram) := by
  refine (skip_busy pc zero (Nat.le_of_lt hi) busy).bind (m := 4) ?_
  intro y h
  refine (probe hi h).weaken ?_
  intro z t
  exact ⟨t.pc.trans (ite_eq_left free),t.index,by rw [t.word,free]; rfl,t.offset,t.rest,t.ram⟩

theorem boot_pipe_found (pc : x.pc = 0x20243b) (zero : x.regs[9] = 0)
    (rows : BootPipes p x.ram) :
    Cert (7*p+4) x (fun z => z.pc = 0x20244e ∧ z.regs[9] = bump p ∧
      z.regs[10] = 0 ∧ z.regs[11] = delta p ∧ KeepsRegs [9,10,11] x.regs z.regs ∧
      z.ram = x.ram) := by
  have := rows.bound
  refine pipe_found pc zero (by omega) ?_ (rows.unused p (Nat.le_refl _) (by omega))
  intro i hi
  unfold used
  rw [(rows.pipes i hi).1]
  decide

theorem no_pipe (pc : x.pc = 0x20243b) (zero : x.regs[9] = 0)
    (busy : ∀ i, i < 16 → used x.ram i ≠ 0) :
    Cert 112 x (fun z => z.pc = 0x202512 ∧ KeepsRegs [9,10,11] x.regs z.regs ∧
      z.ram = x.ram) :=
  (skip_busy pc zero (Nat.le_refl 16) busy).weaken
    (fun _ h => ⟨h.pc.trans (ite_eq_left rfl),h.rest,h.ram⟩)

end Kernel.Proofs.Direct.FsRun.Create
