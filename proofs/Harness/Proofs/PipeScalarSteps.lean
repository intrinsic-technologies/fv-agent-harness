import Harness.Proofs.PipeLoopBranches
import Harness.Spec.Agent.Pipes

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.Low
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Harness.Proofs.KernelSupport.Paging Harness.Proofs.KernelSupport.LifterPaging Harness.Proofs.KernelSupport.KernelRamModel
open scoped X86.Runtime.Syntax
open X86.Machine.Bindings.PhysicalAccess
variable {s t : Cpu} {root a x : BitVec 64} {m : Uart.Bus} {n : Nat}
open Harness.Spec.Runtime Kernel.Spec.PinnedKernel Kernel.Spec.Guarantees Kernel.Spec.World
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Execution
variable {p q : Word} {r : KernelRun} {bs : List UInt8} {i : Nat}
open Device
variable {k : Nat} {v : BitVec n} {bus : Device.Bus}

open Pipes (Below)

structure Still (r : KernelRun) (k l : Nat) : Prop where
  order : k ≤ l
  below : ∀ i, k ≤ i → i < l → Below (r.state (i+1)).cpu.external (r.state i).cpu.external
  quiet : ∀ i, k ≤ i → i < l → NoIssue r i
  high : Held r k l

variable {l u : Nat}

theorem Still.trans (a : Still r k l) (b : Still r l u) : Still r k u := by
  refine ⟨Nat.le_trans a.order b.order,?_,?_,b.high.trans a.high⟩
  · intro j lo hi
    by_cases lt : j < l
    · exact a.below j lo lt
    exact b.below j (by omega) hi
  · intro j lo hi
    by_cases lt : j < l
    · exact a.quiet j lo lt
    exact b.quiet j (by omega) hi

theorem Still.frame (h : Still r k l) :
    Below (r.state l).cpu.external (r.state k).cpu.external := by
  have le := h.order
  have walk : ∀ t, k ≤ t → t ≤ l →
      Below (r.state t).cpu.external (r.state k).cpu.external := by
    intro t start
    induction start with
    | refl => exact fun _ _ _ => rfl
    | @step j lo ih =>
      intro hi x lt
      exact (h.below j lo hi x lt).trans (ih (by omega) x lt)
  exact walk l le (Nat.le_refl _)

theorem Next.still (h : Next r k root q) : Still r k (k+1) := by
  refine ⟨by omega,?_,?_,h.high⟩
  · intro i lo hi
    have eq : i = k := by omega
    subst i
    exact h.below
  · intro i lo hi
    have eq : i = k := by omega
    subst i
    exact h.quiet

theorem num_small (hi : i ≤ 16384) : (num i).toNat = i := by
  unfold num
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]

theorem num_add (i j : Nat) : num i + num j = num (i+j) := by
  exact (BitVec.ofNat_add ..).symm

theorem num_inc (i : Nat) : num i + 1 = num (i+1) := num_add i 1

namespace Loop

structure Advanced (d : Side) (r : KernelRun) (k : Nat) (root : Word) (i n : Nat) : Prop where
  range : Still r k (k+3)
  dest : Reached r (k+3) root (pc d (i+1) n)
  val : reg (stage r (k+3)) (cursor d) = num (i+1)
  other : ∀ j, j ≠ cursor d → reg (stage r (k+3)) j = reg (stage r k) j

theorem advance (d : Side) (o : Ordinary r) (h : Reached r k root (test d)) (hi : i < n)
    (cap : n ≤ 4096) (count : reg (stage r k) 3 = num n)
    (idx : reg (stage r k) (cursor d) = num i) : Advanced d r k root i n := by
  have h₁ := inc d o h
  obtain ⟨h₂,f⟩ := cmp d o h₁.dest
  have cond : cc (stage r (k+2)) 5 = decide (i+1 < n) := by
    rw [cc,f,cmpNe,h₁.other 3 (by cases d <;> decide),count,h₁.val,idx,num_inc,
      num_small (by omega),num_small (by omega),Bool.eq_iff_iff,decide_eq_true_eq,decide_eq_true_eq]
    omega
  have h₃ := jne d o h₂.dest cond
  refine ⟨h₁.still.trans (h₂.still.trans h₃.still),h₃.dest,?_,?_⟩
  · rw [h₃.regs,h₂.regs,h₁.val,idx,num_inc]
  · intro j ne; rw [h₃.regs,h₂.regs,h₁.other j ne]

end Loop
end JobChannel.HTTPS.Agent.Low
