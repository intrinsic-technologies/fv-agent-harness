import Harness.Proofs.BusImage
import X86Proofs.Lift.Lemma.Eval
import X86Proofs.Instructions.Mov.Generated.MR.Triple
import X86Proofs.Instructions.Mov.Generated.M8R8.Triple
import X86Proofs.Instructions.Sub.Generated.MR.Triple
import X86Proofs.Instructions.MovStore.Triple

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

def reg (s : Cpu) (j : BitVec 5) := (Operand.reg j : Operand 64).read s
def lo (s : Cpu) (j : BitVec 5) := (reg s j).setWidth 32

structure Writable (m : Ram) (a : Word) (n : Nat) : Prop extends Backed m a n where
  safe : Safe a n

variable [b : Bindings]

structure At (root : Word) (s : Cpu) (p : Word) (C : Prop) : Prop where
  ready : Active root s
  pc : s.RIP = p
  code : Image s.external.ram
  covered : C

structure WriteEdge (root : Word) (s t : Cpu) (p a : Word) {n : Nat} (v : BitVec n) : Prop where
  step : X86.Machine.step s = some (.next t)
  ready : Active root t
  pc : t.RIP = p
  exactMem : t.external = memStore s.external a v
  ram : t.external.ram = memStore s.external.ram a v
  quiet : t.external.writesRev = s.external.writesRev
  fixed : fixedPart t = fixedPart s

structure Store (root : Word) (s t : Cpu) (p a : Word) {n : Nat} (v : BitVec n) : Prop
    extends WriteEdge root s t p a v where
  regs : ∀ j, reg t j = reg s j

theorem store {op : Cpu → X86Proofs.Effect} {pre : Cpu → Prop}
    {C : Prop} (h : At root s p C) (q : Word) (v : BitVec n) (wr : Writable s.external.ram x (n/8))
    (run : @StepEffect Uart.Bus _ _ _ _ (fetch root) pre (codeRange p bs) op)
    (same : @StepExact Uart.Bus _ _ _ _ (fetch root) pre (codeRange p bs) op)
    (ok : pre s) (part : Slice p bs)
    (mem : (applyWrites s (op s).writes).external = memStore s.external x v)
    (dest : (op s).rip = q)
    (regs : ∀ j, Component.reg j ∉ (op s).components) :
    ∃ t, Store root s t q x v := by
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have here := part.fetch (s := s) h.code
  obtain ⟨t,step,ready,e⟩ := run s h.ready.toReady here ok
  have eq := (same s h.ready.toReady here ok t step).trans mem
  refine ⟨t,⟨⟨step,Ready.active (root := root) ready,e.rip.trans dest,eq,?_,?_,e.agrees.rest⟩,?_⟩⟩
  · rw [eq,store_ram]
  · rw [eq,store_quiet _ _ _ (fun _ lt => wr.low lt)]
  · exact fun j => e.agrees.agree (.reg j) (regs j) rfl

theorem Writable.valid (root : Word) (h : Writable s.external.ram a n) :
    letI := fetch root
    letI := data root
    DataWritable s a n :=
  letI := fetch root
  letI := data root
  ⟨h.limit,h.toBacked,h.safe⟩

theorem sendCount {C : Prop} (h : At root s 0x2028b4 C)
    (eq : reg s 0 + 0 = x) (wr : Writable s.external.ram x 4) :
    ∃ t, Store root s t 0x2028b6 x (lo s 1) := by
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  rw [←eq] at wr ⊢
  exact store h 0x2028b6 (lo s 1) wr
    (mov_m32_r32_low_effect_step_data 0x2028b4 1 (.base 0 .none) (by decide) rfl rfl)
    (mov_m32_r32_low_effect_exact_data 0x2028b4 1 (.base 0 .none) (by decide) rfl rfl)
    ⟨h.pc,wr.valid root⟩ writeCountCode (by exact Lift.applyWrites_mem_external _ _ _) rfl
    (by intro j; simp [movM32R32LowEffect])

end JobChannel.HTTPS.Agent.Low
