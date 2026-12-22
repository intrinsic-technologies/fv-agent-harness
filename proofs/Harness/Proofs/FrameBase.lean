import Harness.Proofs.PipeStackReservation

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

theorem readRbpCode : Slice 0x202521 [0x48,0x89,0xe5] := by
  constructor
  · decide
  · decide
  · kernel_rfl

theorem readRbp (o : Ordinary r) (h : Reached r k root 0x202521) :
    Changed r k root 0x202524 5 (reg (stage r k) 4) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x202524
    (mov_r64_r64_effect_step 0x202521 0x48 0xe5 (by decide) rfl)
    (mov_r64_r64_effect_exact 0x202521 0x48 0xe5 (by decide) rfl)
    h.pc readRbpCode rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 5,.rip]; simp; exact ne) rfl

theorem badFdReadCode : Slice 0x20252e [0x48,0xc7,0xc0,0xf7,0xff,0xff,0xff] := by
  constructor
  · decide
  · decide
  · kernel_rfl

theorem badFdRead (o : Ordinary r) (h : Reached r k root 0x20252e) :
    Changed r k root 0x202535 0 0xfffffffffffffff7 := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x202535
    (mov_r64_imm32_effect_step 0x20252e 0x48 0xc0 (by decide) rfl rfl 0xfffffff7)
    (mov_r64_imm32_effect_exact 0x20252e 0x48 0xc0 (by decide) rfl rfl 0xfffffff7)
    h.pc badFdReadCode rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem writeRbpCode : Slice 0x202721 [0x48,0x89,0xe5] := by
  constructor
  · decide
  · decide
  · kernel_rfl

theorem writeRbp (o : Ordinary r) (h : Reached r k root 0x202721) :
    Changed r k root 0x202724 5 (reg (stage r k) 4) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x202724
    (mov_r64_r64_effect_step 0x202721 0x48 0xe5 (by decide) rfl)
    (mov_r64_r64_effect_exact 0x202721 0x48 0xe5 (by decide) rfl)
    h.pc writeRbpCode rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 5,.rip]; simp; exact ne) rfl

theorem badFdWriteCode : Slice 0x202727 [0x48,0xc7,0xc0,0xf7,0xff,0xff,0xff] := by
  constructor
  · decide
  · decide
  · kernel_rfl

theorem badFdWrite (o : Ordinary r) (h : Reached r k root 0x202727) :
    Changed r k root 0x20272e 0 0xfffffffffffffff7 := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x20272e
    (mov_r64_imm32_effect_step 0x202727 0x48 0xc0 (by decide) rfl rfl 0xfffffff7)
    (mov_r64_imm32_effect_exact 0x202727 0x48 0xc0 (by decide) rfl rfl 0xfffffff7)
    h.pc badFdWriteCode rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

end JobChannel.HTTPS.Agent.Low
