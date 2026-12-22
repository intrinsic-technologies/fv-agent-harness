import Harness.Proofs.SchedFirstOps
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
variable {l u : Nat} {sp ret w : Word} {d : BitVec 5} {slot : Fin 16}

namespace Sched
open X86Proofs.VM
theorem op2074fa (o : Ordinary r) (h : Here r k root 0x2074fa) :
    Put r k root 0x2074fc 0 (0) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,edge,e⟩ := plain h.dest 0x2074fc
    (xor_r32_r32_effect_step 0x2074fa 0xc0 rfl)
    (xor_r32_r32_effect_exact 0x2074fa 0xc0 rfl)
    h.dest.pc bytes2074fa rfl rfl
  have zero : reg t 0 = ((R r k 0).setWidth 32 ^^^ (R r k 0).setWidth 32).setWidth 64 := e.writes
  rw [BitVec.xor_self] at zero
  refine put h.bank (Fetched.change edge o zero ?_)
  · intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

theorem op207504 (o : Ordinary r) (h : Here r k root 0x207504) :
    Put r k root 0x207509 1 (0xc0000100) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,edge,e⟩ := plain h.dest 0x207509
    (mov_r32_imm32_effect_step 0x207504 0xb9 (by unfold MovImmOpcode; decide) 0xc0000100)
    (mov_r32_imm32_effect_exact 0x207504 0xb9 (by unfold MovImmOpcode; decide) 0xc0000100)
    h.dest.pc bytes207504 rfl rfl
  refine put h.bank (Fetched.change edge o e.writes ?_)
  · intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl

theorem op207509 (o : Ordinary r) (h : Here r k root 0x207509) :
    Put r k root 0x20750b 0 (zext (R r k 7)) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,edge,e⟩ := plain h.dest 0x20750b
    (mov_r32_r32_effect_step 0x207509 0xf8 rfl)
    (mov_r32_r32_effect_exact 0x207509 0xf8 rfl)
    h.dest.pc bytes207509 rfl rfl
  refine put h.bank (Fetched.change edge o e.writes ?_)
  · intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem op20750b (o : Ordinary r) (h : Here r k root 0x20750b) :
    Put r k root 0x20750e 2 (R r k 7) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,edge,e⟩ := plain h.dest 0x20750e
    (mov_r64_r64_effect_step 0x20750b 0x48 0xfa (by decide) rfl)
    (mov_r64_r64_effect_exact 0x20750b 0x48 0xfa (by decide) rfl)
    h.dest.pc bytes20750b rfl rfl
  refine put h.bank (Fetched.change edge o e.writes ?_)
  · intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

theorem op20750e (o : Ordinary r) (h : Here r k root 0x20750e) :
    Put r k root 0x207512 2 (R r k 2 >>> 32) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,edge,e⟩ := plain h.dest 0x207512
    (shr_r64_imm8_effect_step 0x20750e 0x48 0xea 0x20 (by decide) rfl rfl)
    (shr_r64_imm8_effect_exact 0x20750e 0x48 0xea 0x20 (by decide) rfl rfl)
    h.dest.pc bytes20750e rfl rfl
  refine put h.bank (Fetched.change edge o e.writes ?_)
  · intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.flags,.rip]; simp; exact ne) rfl

theorem op207514 (o : Ordinary r) (h : Here r k root 0x207514) :
    Put r k root 0x207519 1 (0xc0000101) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,edge,e⟩ := plain h.dest 0x207519
    (mov_r32_imm32_effect_step 0x207514 0xb9 (by unfold MovImmOpcode; decide) 0xc0000101)
    (mov_r32_imm32_effect_exact 0x207514 0xb9 (by unfold MovImmOpcode; decide) 0xc0000101)
    h.dest.pc bytes207514 rfl rfl
  refine put h.bank (Fetched.change edge o e.writes ?_)
  · intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl

theorem op207519 (o : Ordinary r) (h : Here r k root 0x207519) :
    Put r k root 0x20751b 0 (0) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,edge,e⟩ := plain h.dest 0x20751b
    (xor_r32_r32_effect_step 0x207519 0xc0 rfl)
    (xor_r32_r32_effect_exact 0x207519 0xc0 rfl)
    h.dest.pc bytes207519 rfl rfl
  have zero : reg t 0 = ((R r k 0).setWidth 32 ^^^ (R r k 0).setWidth 32).setWidth 64 := e.writes
  rw [BitVec.xor_self] at zero
  refine put h.bank (Fetched.change edge o zero ?_)
  · intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

theorem op20751b (o : Ordinary r) (h : Here r k root 0x20751b) :
    Put r k root 0x20751d 2 (0) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,edge,e⟩ := plain h.dest 0x20751d
    (xor_r32_r32_effect_step 0x20751b 0xd2 rfl)
    (xor_r32_r32_effect_exact 0x20751b 0xd2 rfl)
    h.dest.pc bytes20751b rfl rfl
  have zero : reg t 2 = ((R r k 2).setWidth 32 ^^^ (R r k 2).setWidth 32).setWidth 64 := e.writes
  rw [BitVec.xor_self] at zero
  refine put h.bank (Fetched.change edge o zero ?_)
  · intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.flags,.rip]; simp; exact ne) rfl

end Sched
end JobChannel.HTTPS.Agent.Low
