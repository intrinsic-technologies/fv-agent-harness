import Harness.Proofs.DeviceRegisterStep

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

theorem loadScratchCode : Slice 0x202890 [0x0f,0xb6,0xbe,0x80,0x99,0x62,0x00] := by
  constructor
  · decide
  · decide
  · kernel_rfl

theorem loadScratch (o : Ordinary r) (h : Reached r k root 0x202890)
    (eq : reg (stage r k) 6 + 0x629980 = x) (rd : Backed (stage r k).external.ram x 1) :
    Changed r k root 0x202897 7 ((memLoad (stage r k).external x 8).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  rw [←eq] at rd ⊢
  obtain ⟨t,step,e⟩ := plain h 0x202897
    (movzx_r32_m8_effect_step_data 0x202890 7 (.base 6 (.d32 0x629980)) (by decide) rfl rfl)
    (movzx_r32_m8_effect_exact_data 0x202890 7 (.base 6 (.d32 0x629980)) (by decide) rfl rfl)
    ⟨h.pc,rd.limit,rd⟩ loadScratchCode rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

theorem writeIndexCode : Slice 0x202897 [0x44,0x8d,0x04,0x32] := by
  constructor
  · decide
  · decide
  · kernel_rfl

theorem writeIndex (o : Ordinary r) (h : Reached r k root 0x202897) :
    Changed r k root 0x20289b 8 (((reg (stage r k) 2 + (reg (stage r k) 6 <<< 0) + 0).setWidth 32).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x20289b
    (lea_r32_rex_effect_step 0x202897 0x44 (by decide) 0 (.sib 2 (some 6) 0 .none) (by decide) rfl rfl)
    (lea_r32_rex_effect_exact 0x202897 0x44 (by decide) 0 (.sib 2 (some 6) 0 .none) (by decide) rfl rfl)
    h.pc writeIndexCode rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 8,.rip]; simp; exact ne) rfl

theorem maskIndexCode : Slice 0x20289b [0x41,0x81,0xe0,0xff,0x0f,0x00,0x00] := by
  constructor
  · decide
  · decide
  · kernel_rfl

theorem maskIndex (o : Ordinary r) (h : Reached r k root 0x20289b) :
    Changed r k root 0x2028a2 8 ((lo (stage r k) 8 &&& 4095).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x2028a2
    (and_r32_imm32_rex_effect_step 0x20289b 0x41 0xe0 4095 (by decide) rfl rfl)
    (and_r32_imm32_rex_effect_exact 0x20289b 0x41 0xe0 4095 (by decide) rfl rfl)
    h.pc maskIndexCode rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 8,.flags,.rip]; simp; exact ne) rfl

theorem addCountCode : Slice 0x2028b2 [0x01,0xd9] := by
  constructor
  · decide
  · decide
  · kernel_rfl

theorem addCount (o : Ordinary r) (h : Reached r k root 0x2028b2) :
    Changed r k root 0x2028b4 1 ((lo (stage r k) 1 + lo (stage r k) 3).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x2028b4
    (add_r32_r32_effect_step 0x2028b2 0xd9 rfl)
    (add_r32_r32_effect_exact 0x2028b2 0xd9 rfl)
    h.pc addCountCode rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.flags,.rip]; simp; exact ne) rfl

theorem readIndexCode : Slice 0x202610 [0x8d,0x14,0x08] := by
  constructor
  · decide
  · decide
  · kernel_rfl

theorem readIndex (o : Ordinary r) (h : Reached r k root 0x202610) :
    Changed r k root 0x202613 2 (((reg (stage r k) 0 + (reg (stage r k) 1 <<< 0) + 0).setWidth 32).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x202613
    (lea_r32_effect_step 0x202610 2 (.sib 0 (some 1) 0 .none) (by decide) rfl rfl)
    (lea_r32_effect_exact 0x202610 2 (.sib 0 (some 1) 0 .none) (by decide) rfl rfl)
    h.pc readIndexCode rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

theorem maskReadIndexCode : Slice 0x202613 [0x81,0xe2,0xff,0x0f,0x00,0x00] := by
  constructor
  · decide
  · decide
  · kernel_rfl

theorem maskReadIndex (o : Ordinary r) (h : Reached r k root 0x202613) :
    Changed r k root 0x202619 2 ((lo (stage r k) 2 &&& 4095).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x202619
    (and_r32_imm32_effect_step 0x202613 0xe2 4095 rfl rfl)
    (and_r32_imm32_effect_exact 0x202613 0xe2 4095 rfl rfl)
    h.pc maskReadIndexCode rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.flags,.rip]; simp; exact ne) rfl

theorem loadCellCode : Slice 0x202619 [0x41,0x0f,0xb6,0x94,0x15,0x78,0x29,0x21,0x00] := by
  constructor
  · decide
  · decide
  · kernel_rfl

theorem loadCell (o : Ordinary r) (h : Reached r k root 0x202619)
    (eq : reg (stage r k) 13 + (reg (stage r k) 2 <<< 0) + 0x212978 = x) (rd : Backed (stage r k).external.ram x 1) :
    Changed r k root 0x202622 2 ((memLoad (stage r k).external x 8).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  rw [←eq] at rd ⊢
  obtain ⟨t,step,e⟩ := plain h 0x202622
    (movzx_r32_m8_rex_effect_step_data 0x202619 0x41 (by decide) 2 (.sib 13 (some 2) 0 (.d32 0x212978)) (by decide) rfl rfl)
    (movzx_r32_m8_rex_effect_exact_data 0x202619 0x41 (by decide) 2 (.sib 13 (some 2) 0 (.d32 0x212978)) (by decide) rfl rfl)
    ⟨h.pc,rd.limit,rd⟩ loadCellCode rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

end JobChannel.HTTPS.Agent.Low
