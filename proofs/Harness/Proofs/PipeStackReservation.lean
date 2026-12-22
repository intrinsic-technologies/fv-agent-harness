import Harness.Proofs.PipeReturnPaths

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

open Pipes Loop
variable {u l : Nat} {w : Word} {mem mem' : Ram}

variable {sp : Word} {depth : Nat} {vs : List Word}

def Space (m : Ram) (sp : Word) : Nat → Prop
  | 0 => True
  | j+1 => Cell m (sp-8) ∧ Space m (sp-8) j

theorem Space.fst (h : Space mem sp (depth+1)) : Cell mem (sp-8) := h.1

theorem Space.rest (h : Space mem sp (depth+1)) : Space mem (sp-8) depth := h.2

theorem Space.move (h : Space mem sp depth)
    (f : ∀ a, Cell mem a → Cell mem' a) : Space mem' sp depth := by
  induction depth generalizing sp with
  | zero => exact True.intro
  | succ i ih => exact ⟨f _ h.fst,ih h.rest⟩

theorem Space.limit (h : Space mem sp n) (le : depth ≤ n) : Space mem sp depth := by
  induction depth generalizing sp n with
  | zero => exact True.intro
  | succ d ih =>
    cases n with
    | zero => omega
    | succ n => exact ⟨h.fst,ih h.rest (by omega)⟩

structure Stack (r : KernelRun) (k depth : Nat) (vs : List Word) : Prop where
  free : Space (r.state k).cpu.external (reg (stage r k) 4) depth
  words : Words (r.state k).cpu.external (reg (stage r k) 4) vs

theorem Stack.still (h : Stack r k depth vs) (st : Still r k l)
    (ptr : reg (stage r l) 4 = reg (stage r k) 4) : Stack r l depth vs := by
  refine ⟨?_,h.words.survive ⟨Above.plain st.frame,ptr⟩⟩
  rw [ptr]
  exact h.free.move fun _ c => c.transport st.frame

theorem Stack.push (h : Stack r k (depth+1) vs)
    (step : Pushed r k root q (reg (stage r k) 4 - 8) w) :
    Stack r (k+1) depth (w::vs) := by
  refine ⟨?_,step.words h.words⟩
  rw [step.ptr]
  exact h.free.rest.move fun _ c => step.keep c

theorem Stack.limit (h : Stack r k n vs) (le : depth ≤ n) : Stack r k depth vs :=
  ⟨h.free.limit le,h.words⟩

theorem Stack.start (room : Space (r.state k).cpu.external (reg (stage r k) 4) depth)
    (addr : Contains (r.state k).cpu.external (reg (stage r k) 4) w) : Stack r k depth [w] :=
  ⟨room,addr,True.intro⟩

structure Entering (r : KernelRun) (k : Nat) (root p ret : Word) (depth : Nat) : Prop where
  dest : Reached r k root p
  stack : Stack r k depth [ret]
  low : ret.toNat < 2^32

end JobChannel.HTTPS.Agent.Low
