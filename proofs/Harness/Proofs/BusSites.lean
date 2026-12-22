import Harness.Proofs.BusStore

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
variable [Bindings]

omit [Bindings] in
theorem sendByteCode : Slice 0x2028a2 [0x43,0x88,0xbc,0x06,0x78,0x29,0x21,0x00] := by
  constructor
  · decide
  · decide
  · kernel_rfl

theorem sendByte {C : Prop} (h : At root s 0x2028a2 C)
    (eq : reg s 14 + (reg s 8 <<< 0) + 0x212978 = x) (wr : Writable s.external.ram x 1) :
    ∃ t, Store root s t 0x2028aa x ((reg s 7).setWidth 8) := by
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  rw [←eq] at wr ⊢
  exact store h 0x2028aa ((reg s 7).setWidth 8) wr
    (mov_m8_r8_rex_effect_step_data 0x2028a2 0x43 (by decide) 7 (.sib 14 (some 8) 0 (.d32 0x212978)) (by decide) rfl rfl)
    (mov_m8_r8_rex_effect_exact_data 0x2028a2 0x43 (by decide) 7 (.sib 14 (some 8) 0 (.d32 0x212978)) (by decide) rfl rfl)
    ⟨h.pc,wr.valid root⟩ sendByteCode (by exact Lift.applyWrites_mem_external _ _ _) rfl
    (by intro j; simp [movM8R8Effect])

omit [Bindings] in
theorem stageByteCode : Slice 0x202622 [0x88,0x91,0x80,0x99,0x62,0x00] := by
  constructor
  · decide
  · decide
  · kernel_rfl

theorem stageByte {C : Prop} (h : At root s 0x202622 C)
    (eq : reg s 1 + 0x629980 = x) (wr : Writable s.external.ram x 1) :
    ∃ t, Store root s t 0x202628 x ((reg s 2).setWidth 8) := by
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  rw [←eq] at wr ⊢
  exact store h 0x202628 ((reg s 2).setWidth 8) wr
    (mov_m8_r8_effect_step_data 0x202622 2 (by decide) (.base 1 (.d32 0x629980)) (by decide) rfl rfl)
    (mov_m8_r8_effect_exact_data 0x202622 2 (by decide) (.base 1 (.d32 0x629980)) (by decide) rfl rfl)
    ⟨h.pc,wr.valid root⟩ stageByteCode (by exact Lift.applyWrites_mem_external _ _ _) rfl
    (by intro j; simp [movM8R8Effect])

omit [Bindings] in
theorem advanceHeadCode : Slice 0x20265b [0x41,0x89,0x44,0x24,0xfc] := by
  constructor
  · decide
  · decide
  · kernel_rfl

theorem advanceHead {C : Prop} (h : At root s 0x20265b C)
    (eq : reg s 12 + 0xfffffffffffffffc = x) (wr : Writable s.external.ram x 4) :
    ∃ t, Store root s t 0x202660 x (lo s 0) := by
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  rw [←eq] at wr ⊢
  exact store h 0x202660 (lo s 0) wr
    (mov_m32_r32_effect_step_data 0x20265b 0x41 (by decide) 0 (.sib 12 none 0 (.d8 0xfc)) (by decide) rfl rfl)
    (mov_m32_r32_effect_exact_data 0x20265b 0x41 (by decide) 0 (.sib 12 none 0 (.d8 0xfc)) (by decide) rfl rfl)
    ⟨h.pc,wr.valid root⟩ advanceHeadCode (by exact Lift.applyWrites_mem_external _ _ _) rfl
    (by intro j; simp)

omit [Bindings] in
theorem reduceCountCode : Slice 0x202660 [0x41,0x29,0x1c,0x24] := by
  constructor
  · decide
  · decide
  · kernel_rfl

theorem reduceCount {C : Prop} (h : At root s 0x202660 C)
    (eq : reg s 12 + 0 = x) (wr : Writable s.external.ram x 4) :
    ∃ t, Store root s t 0x202664 x (memLoad s.external x 32 - lo s 3) := by
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  rw [←eq] at wr ⊢
  exact store h 0x202664 (memLoad s.external (reg s 12 + 0) 32 - lo s 3) wr
    (sub_m32_r32_rex_effect_step_data 0x202660 0x41 (by decide) 3 (.sib 12 none 0 .none) (by decide) rfl rfl)
    (sub_m32_r32_rex_effect_exact_data 0x202660 0x41 (by decide) 3 (.sib 12 none 0 .none) (by decide) rfl rfl)
    ⟨h.pc,wr.valid root,wr.toBacked⟩ reduceCountCode (by exact Lift.applyWrites_mem_external _ _ _) rfl
    (by intro j; simp)

end JobChannel.HTTPS.Agent.Low
