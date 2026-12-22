import Harness.Proofs.PipePhysicalStores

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

theorem sendCountPtrCode : Slice 0x202872 [0x49,0x8d,0x86,0x70,0x29,0x21,0x00] := by
  constructor
  · decide
  · decide
  · kernel_rfl

theorem sendCountPtr (o : Ordinary r) (h : Reached r k root 0x202872) :
    Changed r k root 0x202879 0 (reg (stage r k) 14 + 0x212970) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x202879
    (lea_r64_effect_step 0x202872 0x49 (by decide) 0 (.base 14 (.d32 0x212970)) (by decide) rfl rfl)
    (lea_r64_effect_exact 0x202872 0x49 (by decide) 0 (.base 14 (.d32 0x212970)) (by decide) rfl rfl)
    h.pc sendCountPtrCode rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem readCountCode : Slice 0x202879 [0x8b,0x08] := by
  constructor
  · decide
  · decide
  · kernel_rfl

theorem readCount (o : Ordinary r) (h : Reached r k root 0x202879)
    (eq : reg (stage r k) 0 + 0 = x) (rd : Backed (stage r k).external.ram x 4) :
    Changed r k root 0x20287b 1 ((memLoad (stage r k).external x 32).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  rw [←eq] at rd ⊢
  obtain ⟨t,step,e⟩ := plain h 0x20287b
    (mov_r32_m32_low_effect_step_data 0x202879 1 (.base 0 .none) (by decide) rfl rfl)
    (mov_r32_m32_low_effect_exact_data 0x202879 1 (.base 0 .none) (by decide) rfl rfl)
    ⟨h.pc,rd.limit,rd⟩ readCountCode rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl

theorem readHeadOutCode : Slice 0x20287b [0x41,0x8b,0x96,0x6c,0x29,0x21,0x00] := by
  constructor
  · decide
  · decide
  · kernel_rfl

theorem readHeadOut (o : Ordinary r) (h : Reached r k root 0x20287b)
    (eq : reg (stage r k) 14 + 0x21296c = x) (rd : Backed (stage r k).external.ram x 4) :
    Changed r k root 0x202882 2 ((memLoad (stage r k).external x 32).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  rw [←eq] at rd ⊢
  obtain ⟨t,step,e⟩ := plain h 0x202882
    (mov_r32_m32_effect_step_data 0x20287b 0x41 (by decide) 2 (.base 14 (.d32 0x21296c)) (by decide) rfl rfl)
    (mov_r32_m32_effect_exact_data 0x20287b 0x41 (by decide) 2 (.base 14 (.d32 0x21296c)) (by decide) rfl rfl)
    ⟨h.pc,rd.limit,rd⟩ readHeadOutCode rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

theorem setTailCode : Slice 0x202882 [0x01,0xca] := by
  constructor
  · decide
  · decide
  · kernel_rfl

theorem setTail (o : Ordinary r) (h : Reached r k root 0x202882) :
    Changed r k root 0x202884 2 ((lo (stage r k) 2 + lo (stage r k) 1).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x202884
    (add_r32_r32_effect_step 0x202882 0xca rfl)
    (add_r32_r32_effect_exact 0x202882 0xca rfl)
    h.pc setTailCode rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.flags,.rip]; simp; exact ne) rfl

theorem zeroSendCode : Slice 0x202884 [0x31,0xf6] := by
  constructor
  · decide
  · decide
  · kernel_rfl

theorem zeroSend (o : Ordinary r) (h : Reached r k root 0x202884) :
    Changed r k root 0x202886 6 0 := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x202886
    (xor_r32_r32_effect_step 0x202884 0xf6 rfl)
    (xor_r32_r32_effect_exact 0x202884 0xf6 rfl)
    h.pc zeroSendCode rfl rfl
  refine Fetched.change step o (by have eq : reg t 6 = (lo (stage r k) 6 ^^^ lo (stage r k) 6).setWidth 64 := e.writes; rw [BitVec.xor_self] at eq; exact eq) ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.flags,.rip]; simp; exact ne) rfl

theorem readHeadInCode : Slice 0x202605 [0x41,0x8b,0x85,0x6c,0x29,0x21,0x00] := by
  constructor
  · decide
  · decide
  · kernel_rfl

theorem readHeadIn (o : Ordinary r) (h : Reached r k root 0x202605)
    (eq : reg (stage r k) 13 + 0x21296c = x) (rd : Backed (stage r k).external.ram x 4) :
    Changed r k root 0x20260c 0 ((memLoad (stage r k).external x 32).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  rw [←eq] at rd ⊢
  obtain ⟨t,step,e⟩ := plain h 0x20260c
    (mov_r32_m32_effect_step_data 0x202605 0x41 (by decide) 0 (.base 13 (.d32 0x21296c)) (by decide) rfl rfl)
    (mov_r32_m32_effect_exact_data 0x202605 0x41 (by decide) 0 (.base 13 (.d32 0x21296c)) (by decide) rfl rfl)
    ⟨h.pc,rd.limit,rd⟩ readHeadInCode rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem zeroReceiveCode : Slice 0x20260c [0x31,0xc9] := by
  constructor
  · decide
  · decide
  · kernel_rfl

theorem zeroReceive (o : Ordinary r) (h : Reached r k root 0x20260c) :
    Changed r k root 0x20260e 1 0 := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x20260e
    (xor_r32_r32_effect_step 0x20260c 0xc9 rfl)
    (xor_r32_r32_effect_exact 0x20260c 0xc9 rfl)
    h.pc zeroReceiveCode rfl rfl
  refine Fetched.change step o (by have eq : reg t 1 = (lo (stage r k) 1 ^^^ lo (stage r k) 1).setWidth 64 := e.writes; rw [BitVec.xor_self] at eq; exact eq) ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.flags,.rip]; simp; exact ne) rfl

theorem readHeadAgainCode : Slice 0x20264f [0x41,0x8b,0x44,0x24,0xfc] := by
  constructor
  · decide
  · decide
  · kernel_rfl

theorem readHeadAgain (o : Ordinary r) (h : Reached r k root 0x20264f)
    (eq : reg (stage r k) 12 + 0xfffffffffffffffc = x) (rd : Backed (stage r k).external.ram x 4) :
    Changed r k root 0x202654 0 ((memLoad (stage r k).external x 32).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  rw [←eq] at rd ⊢
  obtain ⟨t,step,e⟩ := plain h 0x202654
    (mov_r32_m32_effect_step_data 0x20264f 0x41 (by decide) 0 (.sib 12 none 0 (.d8 0xfc)) (by decide) rfl rfl)
    (mov_r32_m32_effect_exact_data 0x20264f 0x41 (by decide) 0 (.sib 12 none 0 (.d8 0xfc)) (by decide) rfl rfl)
    ⟨h.pc,rd.limit,rd⟩ readHeadAgainCode rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem addHeadCode : Slice 0x202654 [0x01,0xd8] := by
  constructor
  · decide
  · decide
  · kernel_rfl

theorem addHead (o : Ordinary r) (h : Reached r k root 0x202654) :
    Changed r k root 0x202656 0 ((lo (stage r k) 0 + lo (stage r k) 3).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x202656
    (add_r32_r32_effect_step 0x202654 0xd8 rfl)
    (add_r32_r32_effect_exact 0x202654 0xd8 rfl)
    h.pc addHeadCode rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

theorem wrapHeadCode : Slice 0x202656 [0x25,0xff,0x0f,0x00,0x00] := by
  constructor
  · decide
  · decide
  · kernel_rfl

theorem wrapHead (o : Ordinary r) (h : Reached r k root 0x202656) :
    Changed r k root 0x20265b 0 ((lo (stage r k) 0 &&& 4095).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x20265b
    (and_eax_imm32_effect_step 0x202656 4095)
    (and_eax_imm32_effect_exact 0x202656 4095)
    h.pc wrapHeadCode rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

end JobChannel.HTTPS.Agent.Low
