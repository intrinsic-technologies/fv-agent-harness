import Harness.Proofs.PipeStackStores
import X86Proofs.Instructions.Mov.Triple
import X86Proofs.Instructions.Test.Generated.RR.Triple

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

theorem toSrcCode : Slice 0x202630 [0xba,0x80,0x99,0x62,0x00] := by
  constructor
  · decide
  · decide
  · kernel_rfl

theorem toSrc (o : Ordinary r) (h : Reached r k root 0x202630) :
    Changed r k root 0x202635 2 0x00629980 := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x202635
    (mov_r32_imm32_effect_step 0x202630 0xba (by unfold MovImmOpcode; decide) 0x00629980)
    (mov_r32_imm32_effect_exact 0x202630 0xba (by unfold MovImmOpcode; decide) 0x00629980)
    h.pc toSrcCode rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

theorem toProcCode : Slice 0x202635 [0x4c,0x89,0xff] := by
  constructor
  · decide
  · decide
  · kernel_rfl

theorem toProc (o : Ordinary r) (h : Reached r k root 0x202635) :
    Changed r k root 0x202638 7 (reg (stage r k) 15) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x202638
    (mov_r64_r64_effect_step 0x202635 0x4c 0xff (by decide) rfl)
    (mov_r64_r64_effect_exact 0x202635 0x4c 0xff (by decide) rfl)
    h.pc toProcCode rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

theorem toDstCode : Slice 0x202638 [0x4c,0x89,0xf6] := by
  constructor
  · decide
  · decide
  · kernel_rfl

theorem toDst (o : Ordinary r) (h : Reached r k root 0x202638) :
    Changed r k root 0x20263b 6 (reg (stage r k) 14) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x20263b
    (mov_r64_r64_effect_step 0x202638 0x4c 0xf6 (by decide) rfl)
    (mov_r64_r64_effect_exact 0x202638 0x4c 0xf6 (by decide) rfl)
    h.pc toDstCode rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

theorem toLenCode : Slice 0x20263b [0x48,0x89,0xd9] := by
  constructor
  · decide
  · decide
  · kernel_rfl

theorem toLen (o : Ordinary r) (h : Reached r k root 0x20263b) :
    Changed r k root 0x20263e 1 (reg (stage r k) 3) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x20263e
    (mov_r64_r64_effect_step 0x20263b 0x48 0xd9 (by decide) rfl)
    (mov_r64_r64_effect_exact 0x20263b 0x48 0xd9 (by decide) rfl)
    h.pc toLenCode rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl

theorem fromDstCode : Slice 0x202856 [0xbe,0x80,0x99,0x62,0x00] := by
  constructor
  · decide
  · decide
  · kernel_rfl

theorem fromDst (o : Ordinary r) (h : Reached r k root 0x202856) :
    Changed r k root 0x20285b 6 0x00629980 := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x20285b
    (mov_r32_imm32_effect_step 0x202856 0xbe (by unfold MovImmOpcode; decide) 0x00629980)
    (mov_r32_imm32_effect_exact 0x202856 0xbe (by unfold MovImmOpcode; decide) 0x00629980)
    h.pc fromDstCode rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

theorem fromLenCode : Slice 0x20285b [0x48,0x89,0xd9] := by
  constructor
  · decide
  · decide
  · kernel_rfl

theorem fromLen (o : Ordinary r) (h : Reached r k root 0x20285b) :
    Changed r k root 0x20285e 1 (reg (stage r k) 3) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x20285e
    (mov_r64_r64_effect_step 0x20285b 0x48 0xd9 (by decide) rfl)
    (mov_r64_r64_effect_exact 0x20285b 0x48 0xd9 (by decide) rfl)
    h.pc fromLenCode rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl

theorem fromRetCode : Slice 0x202863 [0x48,0x89,0xc1] := by
  constructor
  · decide
  · decide
  · kernel_rfl

theorem fromRet (o : Ordinary r) (h : Reached r k root 0x202863) :
    Changed r k root 0x202866 1 (reg (stage r k) 0) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x202866
    (mov_r64_r64_effect_step 0x202863 0x48 0xc1 (by decide) rfl)
    (mov_r64_r64_effect_exact 0x202863 0x48 0xc1 (by decide) rfl)
    h.pc fromRetCode rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl

theorem fromFaultCode : Slice 0x202866 [0x48,0xc7,0xc0,0xf2,0xff,0xff,0xff] := by
  constructor
  · decide
  · decide
  · kernel_rfl

theorem fromFault (o : Ordinary r) (h : Reached r k root 0x202866) :
    Changed r k root 0x20286d 0 0xfffffffffffffff2 := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x20286d
    (mov_r64_imm32_effect_step 0x202866 0x48 0xc0 (by decide) rfl rfl 0xfffffff2)
    (mov_r64_imm32_effect_exact 0x202866 0x48 0xc0 (by decide) rfl rfl 0xfffffff2)
    h.pc fromFaultCode rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem toFaultCode : Slice 0x202646 [0x48,0xc7,0xc0,0xf2,0xff,0xff,0xff] := by
  constructor
  · decide
  · decide
  · kernel_rfl

theorem toFault (o : Ordinary r) (h : Reached r k root 0x202646) :
    Changed r k root 0x20264d 0 0xfffffffffffffff2 ∧
    Loop.flags (stage r (k+1)) = Loop.flags (stage r k) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x20264d
    (mov_r64_imm32_effect_step 0x202646 0x48 0xc0 (by decide) rfl rfl 0xfffffff2)
    (mov_r64_imm32_effect_exact 0x202646 0x48 0xc0 (by decide) rfl rfl 0xfffffff2)
    h.pc toFaultCode rfl rfl
  refine ⟨Fetched.change step o e.writes ?_,by
    rw [(Fetched.result step o).next o]
    exact e.agrees.agree .flags (by change _ ∉ [Component.reg 0,.rip]; decide) rfl⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

end JobChannel.HTTPS.Agent.Low
