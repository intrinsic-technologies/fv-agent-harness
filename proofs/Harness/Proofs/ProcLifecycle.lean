import Harness.Proofs.ProcSignal
import Harness.Proofs.StackSourceCopy
import X86Proofs.Instructions.Not.Generated.R.Triple
import X86Proofs.Instructions.Sub.Generated.Imm8.Triple
import X86Proofs.Instructions.Test.Generated.R8Imm8.Triple
import X86Proofs.Instructions.Cmov.Generated.RR.Triple
import Harness.Proofs.CopyBridge
import X86Proofs.Instructions.Add.Generated.Imm32.Triple
import X86Proofs.Instructions.Mov.Generated.R8Imm8.Triple
import X86Proofs.Instructions.And.Generated.Imm8.Triple
import X86Proofs.Instructions.Movzx.Generated.RR16.Triple
import X86Proofs.Instructions.Shl.Generated.R.Triple
import Harness.Proofs.CopyFault

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.Low
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Harness.Proofs.KernelSupport.Paging Harness.Proofs.KernelSupport.LifterPaging Harness.Proofs.KernelSupport.KernelRamModel
open scoped X86.Runtime.Syntax
open X86.Machine.Bindings.PhysicalAccess
open Harness.Spec.Runtime Kernel.Spec.PinnedKernel Kernel.Spec.Guarantees Kernel.Spec.World
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Execution
open Device X86Proofs.VM Loop

namespace Channel
open _root_.JobChannel.HTTPS.Agent.Low.Direct (Flow StackPart Protected)
open _root_.JobChannel.HTTPS.Agent.Low.Dispatch (load32LowStep store32ImmStep cmpMem64Step)
open _root_.JobChannel.HTTPS.Agent.Pipes (small_add Stationary)

variable {root ret sp : Word} {r : KernelRun} {k l : Nat} {P : Word → Prop}

private theorem b201c50 : Slice 0x201c50 [0x55] := by constructor; decide; decide; kernel_rfl
private theorem b201c51 : Slice 0x201c51 [0x48, 0x89, 0xe5] := by constructor; decide; decide; kernel_rfl
private theorem b201c54 : Slice 0x201c54 [0x41, 0x57] := by constructor; decide; decide; kernel_rfl
private theorem b201c56 : Slice 0x201c56 [0x41, 0x56] := by constructor; decide; decide; kernel_rfl
private theorem b201c58 : Slice 0x201c58 [0x41, 0x55] := by constructor; decide; decide; kernel_rfl
private theorem b201c5a : Slice 0x201c5a [0x41, 0x54] := by constructor; decide; decide; kernel_rfl
private theorem b201c5c : Slice 0x201c5c [0x53] := by constructor; decide; decide; kernel_rfl
private theorem b201c5d : Slice 0x201c5d [0x48, 0x83, 0xec, 0x28] := by constructor; decide; decide; kernel_rfl
private theorem b201c61 : Slice 0x201c61 [0x48, 0x89, 0x4d, 0xc8] := by constructor; decide; decide; kernel_rfl
private theorem b201c65 : Slice 0x201c65 [0x49, 0x89, 0xd7] := by constructor; decide; decide; kernel_rfl
private theorem b201c68 : Slice 0x201c68 [0x49, 0x89, 0xfc] := by constructor; decide; decide; kernel_rfl
private theorem b201c6b : Slice 0x201c6b [0x45, 0x31, 0xed] := by constructor; decide; decide; kernel_rfl
private theorem b201c6e : Slice 0x201c6e [0xbb, 0xc0, 0xd4, 0x20, 0x00] := by constructor; decide; decide; kernel_rfl
private theorem b201c73 : Slice 0x201c73 [0x45, 0x31, 0xf6] := by constructor; decide; decide; kernel_rfl
private theorem b201c76 : Slice 0x201c76 [0x45, 0x31, 0xc9] := by constructor; decide; decide; kernel_rfl
private theorem b201c79 : Slice 0x201c79 [0x48, 0x89, 0x75, 0xc0] := by constructor; decide; decide; kernel_rfl
private theorem b201c7d : Slice 0x201c7d [0x0f, 0x1f, 0x00] := by constructor; decide; decide; kernel_rfl
private theorem b201c80 : Slice 0x201c80 [0x8b, 0x0b] := by constructor; decide; decide; kernel_rfl
private theorem b201c82 : Slice 0x201c82 [0xb0, 0x01] := by constructor; decide; decide; kernel_rfl
private theorem b201c84 : Slice 0x201c84 [0x85, 0xc9] := by constructor; decide; decide; kernel_rfl
private theorem b201c86 : Slice 0x201c86 [0x74, 0x78] := by constructor; decide; decide; kernel_rfl
private theorem b201c88 : Slice 0x201c88 [0x8b, 0x53, 0x08] := by constructor; decide; decide; kernel_rfl
private theorem b201c8b : Slice 0x201c8b [0x41, 0x3b, 0x94, 0x24, 0xb4, 0x02, 0x00, 0x00] := by constructor; decide; decide; kernel_rfl
private theorem b201c93 : Slice 0x201c93 [0x75, 0x6b] := by constructor; decide; decide; kernel_rfl
private theorem b201c95 : Slice 0x201c95 [0x85, 0xf6] := by constructor; decide; decide; kernel_rfl
private theorem b201c97 : Slice 0x201c97 [0x7e, 0x05] := by constructor; decide; decide; kernel_rfl
private theorem b201c99 : Slice 0x201c99 [0x39, 0x73, 0x04] := by constructor; decide; decide; kernel_rfl
private theorem b201c9c : Slice 0x201c9c [0x75, 0x62] := by constructor; decide; decide; kernel_rfl
private theorem b201c9e : Slice 0x201c9e [0x41, 0xb9, 0x01, 0x00, 0x00, 0x00] := by constructor; decide; decide; kernel_rfl
private theorem b201ca4 : Slice 0x201ca4 [0x83, 0xf9, 0x03] := by constructor; decide; decide; kernel_rfl
private theorem b201ca7 : Slice 0x201ca7 [0x75, 0x57] := by constructor; decide; decide; kernel_rfl
private theorem b201ca9 : Slice 0x201ca9 [0x4d, 0x85, 0xff] := by constructor; decide; decide; kernel_rfl
private theorem b201cac : Slice 0x201cac [0x74, 0x3c] := by constructor; decide; decide; kernel_rfl
private theorem b201cae : Slice 0x201cae [0x8b, 0x43, 0x20] := by constructor; decide; decide; kernel_rfl
private theorem b201cb1 : Slice 0x201cb1 [0x89, 0x45, 0xd4] := by constructor; decide; decide; kernel_rfl
private theorem b201cb4 : Slice 0x201cb4 [0xb9, 0x04, 0x00, 0x00, 0x00] := by constructor; decide; decide; kernel_rfl
private theorem b201cb9 : Slice 0x201cb9 [0x48, 0x89, 0x7d, 0xb8] := by constructor; decide; decide; kernel_rfl
private theorem b201cbd : Slice 0x201cbd [0x4c, 0x89, 0xe7] := by constructor; decide; decide; kernel_rfl
private theorem b201cc0 : Slice 0x201cc0 [0x4c, 0x89, 0xfe] := by constructor; decide; decide; kernel_rfl
private theorem b201cc3 : Slice 0x201cc3 [0x48, 0x8d, 0x55, 0xd4] := by constructor; decide; decide; kernel_rfl
private theorem b201cc7 : Slice 0x201cc7 [0xe8, 0xc4, 0x3e, 0x00, 0x00] := by constructor; decide; decide; kernel_rfl
private theorem b201ccc : Slice 0x201ccc [0x41, 0xb9, 0x01, 0x00, 0x00, 0x00] := by constructor; decide; decide; kernel_rfl
private theorem b201cd2 : Slice 0x201cd2 [0x48, 0x8b, 0x7d, 0xb8] := by constructor; decide; decide; kernel_rfl
private theorem b201cd6 : Slice 0x201cd6 [0x48, 0x8b, 0x75, 0xc0] := by constructor; decide; decide; kernel_rfl
private theorem b201cda : Slice 0x201cda [0x48, 0x85, 0xc0] := by constructor; decide; decide; kernel_rfl
private theorem b201cdd : Slice 0x201cdd [0x48, 0xc7, 0xc0, 0xf2, 0xff, 0xff, 0xff] := by constructor; decide; decide; kernel_rfl
private theorem b201ce4 : Slice 0x201ce4 [0x48, 0x0f, 0x45, 0xf8] := by constructor; decide; decide; kernel_rfl
private theorem b201ce8 : Slice 0x201ce8 [0x75, 0x11] := by constructor; decide; decide; kernel_rfl
private theorem b201cea : Slice 0x201cea [0x8b, 0x7b, 0x04] := by constructor; decide; decide; kernel_rfl
private theorem b201ced : Slice 0x201ced [0x48, 0xc7, 0x03, 0x00, 0x00, 0x00, 0x00] := by constructor; decide; decide; kernel_rfl
private theorem b201cf4 : Slice 0x201cf4 [0xc7, 0x43, 0x08, 0x00, 0x00, 0x00, 0x00] := by constructor; decide; decide; kernel_rfl
private theorem b201cfb : Slice 0x201cfb [0x31, 0xc0] := by constructor; decide; decide; kernel_rfl
private theorem b201cfd : Slice 0x201cfd [0x0f, 0x1f, 0x00] := by constructor; decide; decide; kernel_rfl
private theorem b201d00 : Slice 0x201d00 [0x84, 0xc0] := by constructor; decide; decide; kernel_rfl
private theorem b201d02 : Slice 0x201d02 [0x74, 0x20] := by constructor; decide; decide; kernel_rfl
private theorem b201d04 : Slice 0x201d04 [0x49, 0x83, 0xfd, 0x0f] := by constructor; decide; decide; kernel_rfl
private theorem b201d08 : Slice 0x201d08 [0x49, 0x8d, 0x45, 0x01] := by constructor; decide; decide; kernel_rfl
private theorem b201d0c : Slice 0x201d0c [0x41, 0x0f, 0x93, 0xc6] := by constructor; decide; decide; kernel_rfl
private theorem b201d10 : Slice 0x201d10 [0x48, 0x81, 0xc3, 0x90, 0x03, 0x00, 0x00] := by constructor; decide; decide; kernel_rfl
private theorem b201d17 : Slice 0x201d17 [0x49, 0x89, 0xc5] := by constructor; decide; decide; kernel_rfl
private theorem b201d1a : Slice 0x201d1a [0x48, 0x83, 0xf8, 0x10] := by constructor; decide; decide; kernel_rfl
private theorem b201d1e : Slice 0x201d1e [0x0f, 0x85, 0x5c, 0xff, 0xff, 0xff] := by constructor; decide; decide; kernel_rfl
private theorem b201d24 : Slice 0x201d24 [0x41, 0xf6, 0xc6, 0x01] := by constructor; decide; decide; kernel_rfl
private theorem b201d28 : Slice 0x201d28 [0x74, 0x1b] := by constructor; decide; decide; kernel_rfl
private theorem b201d2a : Slice 0x201d2a [0x45, 0x85, 0xc9] := by constructor; decide; decide; kernel_rfl
private theorem b201d2d : Slice 0x201d2d [0x74, 0x0f] := by constructor; decide; decide; kernel_rfl
private theorem b201d2f : Slice 0x201d2f [0x48, 0x8b, 0x7d, 0xc8] := by constructor; decide; decide; kernel_rfl
private theorem b201d33 : Slice 0x201d33 [0xf7, 0xd7] := by constructor; decide; decide; kernel_rfl
private theorem b201d35 : Slice 0x201d35 [0x83, 0xe7, 0x01] := by constructor; decide; decide; kernel_rfl
private theorem b201d38 : Slice 0x201d38 [0x48, 0xc1, 0xe7, 0x3e] := by constructor; decide; decide; kernel_rfl
private theorem b201d3c : Slice 0x201d3c [0xeb, 0x07] := by constructor; decide; decide; kernel_rfl
private theorem b201d3e : Slice 0x201d3e [0x48, 0xc7, 0xc7, 0xf6, 0xff, 0xff, 0xff] := by constructor; decide; decide; kernel_rfl
private theorem b201d45 : Slice 0x201d45 [0x48, 0x89, 0xf8] := by constructor; decide; decide; kernel_rfl
private theorem b201d48 : Slice 0x201d48 [0x48, 0x83, 0xc4, 0x28] := by constructor; decide; decide; kernel_rfl
private theorem b201d4c : Slice 0x201d4c [0x5b] := by constructor; decide; decide; kernel_rfl
private theorem b201d4d : Slice 0x201d4d [0x41, 0x5c] := by constructor; decide; decide; kernel_rfl
private theorem b201d4f : Slice 0x201d4f [0x41, 0x5d] := by constructor; decide; decide; kernel_rfl
private theorem b201d51 : Slice 0x201d51 [0x41, 0x5e] := by constructor; decide; decide; kernel_rfl
private theorem b201d53 : Slice 0x201d53 [0x41, 0x5f] := by constructor; decide; decide; kernel_rfl
private theorem b201d55 : Slice 0x201d55 [0x5d] := by constructor; decide; decide; kernel_rfl
private theorem b201d56 : Slice 0x201d56 [0xc3] := by constructor; decide; decide; kernel_rfl

open Sched (R M D Slot proc field fieldNat)
variable {slot s : Slot} {p q a : Word} {u : Nat}

private theorem markWait (o : Ordinary r) (h : Reached r k root 0x201c82) :
    Changed r k root 0x201c84 0 (mergeGPR 8 1 (R r k 0)) := by
  letI := binding r k; letI : MemoryLayout Uart.Bus := layout; letI := fetch root; letI := data root
  obtain ⟨_,step,e⟩ := plain h 0x201c84
    (mov_r8_imm8_effect_step 0x201c82 0xb0 (by decide) 1)
    (mov_r8_imm8_effect_exact 0x201c82 0xb0 (by decide) 1) h.pc b201c82 rfl rfl
  exact Fetched.change step o e.writes fun z ne =>
    e.agrees.agree (.reg z) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

private theorem incWait (o : Ordinary r) (h : Reached r k root 0x201d10) :
    Changed r k root 0x201d17 3 (R r k 3 + 912) := by
  letI := binding r k; letI : MemoryLayout Uart.Bus := layout; letI := fetch root; letI := data root
  obtain ⟨_,step,e⟩ := plain h 0x201d17
    (add_r64_imm32_effect_step 0x201d10 0x48 0xc3 912 (by decide) rfl rfl)
    (add_r64_imm32_effect_exact 0x201d10 0x48 0xc3 912 (by decide) rfl rfl) h.pc b201d10 rfl rfl
  exact Fetched.change step o e.writes fun z ne =>
    e.agrees.agree (.reg z) (by change _ ∉ [Component.reg 3,.flags,.rip]; simp; exact ne) rfl

private theorem waitPid (o : Ordinary r) (h : Reached r k root 0x201c95) :
    Retained r k root 0x201c97 ∧
    cc (stage r (k+1)) 14 = nonPositive (lo (stage r k) 6) := by
  letI := binding r k; letI : MemoryLayout Uart.Bus := layout; letI := fetch root; letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x201c97
    (test_r32_r32_effect_step 0x201c95 0xf6 rfl)
    (test_r32_r32_effect_exact 0x201c95 0xf6 rfl) h.pc b201c95 rfl rfl
  have hf : (testFlags (lo (stage r k) 6 &&& lo (stage r k) 6)).Allows (flags t) := e.flags
  rw [BitVec.and_self] at hf
  refine ⟨Fetched.keep step o (fun j => e.agrees.agree (.reg j) (by simp) rfl),?_⟩
  rw [cc,(Fetched.result step o).next o]; exact testNonPositive hf

private theorem waitAny (o : Ordinary r) (h : Reached r k root 0x201d2a) :
    Retained r k root 0x201d2d ∧
    cc (stage r (k+1)) 4 = decide (lo (stage r k) 9 = 0) := by
  letI := binding r k; letI : MemoryLayout Uart.Bus := layout; letI := fetch root; letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x201d2d
    (test_r32_r32_rex_effect_step 0x201d2a 0x45 0xc9 (by decide) rfl)
    (test_r32_r32_rex_effect_exact 0x201d2a 0x45 0xc9 (by decide) rfl) h.pc b201d2a rfl rfl
  have hf : (testFlags (lo (stage r k) 9 &&& lo (stage r k) 9)).Allows (flags t) := e.flags
  rw [BitVec.and_self] at hf
  refine ⟨Fetched.keep step o (fun j => e.agrees.agree (.reg j) (by simp) rfl),?_⟩
  rw [cc,(Fetched.result step o).next o]; exact testFlags_zf hf

private theorem waitAlloc (o : Ordinary r) (h : Reached r k root 0x201c5d) :
    Changed r k root 0x201c61 4 (R r k 4 - 40) := by
  letI := binding r k; letI : MemoryLayout Uart.Bus := layout; letI := fetch root; letI := data root
  obtain ⟨_,step,e⟩ := plain h 0x201c61
    (sub_r64_imm8_effect_step 0x201c5d 0x48 0xec 40 (by decide) rfl rfl)
    (sub_r64_imm8_effect_exact 0x201c5d 0x48 0xec 40 (by decide) rfl rfl) h.pc b201c5d rfl rfl
  exact Fetched.change step o e.writes fun z ne =>
    e.agrees.agree (.reg z) (by change _ ∉ [Component.reg 4,.flags,.rip]; simp; exact ne) rfl

private theorem waitNot (o : Ordinary r) (h : Reached r k root 0x201d33) :
    Changed r k root 0x201d35 7 ((~~~(lo (stage r k) 7)).setWidth 64) := by
  letI := binding r k; letI : MemoryLayout Uart.Bus := layout; letI := fetch root; letI := data root
  obtain ⟨_,step,e⟩ := plain h 0x201d35
    (not_r32_effect_step 0x201d33 0xd7 rfl rfl)
    (not_r32_effect_exact 0x201d33 0xd7 rfl rfl) h.pc b201d33 rfl rfl
  exact Fetched.change step o e.writes fun z ne =>
    e.agrees.agree (.reg z) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

private theorem waitBit (o : Ordinary r) (h : Reached r k root 0x201d35) :
    Changed r k root 0x201d38 7 ((lo (stage r k) 7 &&& 1).setWidth 64) := by
  letI := binding r k; letI : MemoryLayout Uart.Bus := layout; letI := fetch root; letI := data root
  obtain ⟨_,step,e⟩ := plain h 0x201d38
    (and_r32_imm8_effect_step 0x201d35 0xe7 1 rfl rfl)
    (and_r32_imm8_effect_exact 0x201d35 0xe7 1 rfl rfl) h.pc b201d35 rfl rfl
  exact Fetched.change step o e.writes fun z ne =>
    e.agrees.agree (.reg z) (by change _ ∉ [Component.reg 7,.flags,.rip]; simp; exact ne) rfl

private theorem waitShift (o : Ordinary r) (h : Reached r k root 0x201d38) :
    Changed r k root 0x201d3c 7 (R r k 7 <<< 62) := by
  letI := binding r k; letI : MemoryLayout Uart.Bus := layout; letI := fetch root; letI := data root
  obtain ⟨_,step,e⟩ := plain h 0x201d3c
    (shl_r64_imm8_effect_step 0x201d38 0x48 0xe7 62 (by decide) rfl rfl)
    (shl_r64_imm8_effect_exact 0x201d38 0x48 0xe7 62 (by decide) rfl rfl) h.pc b201d38 rfl rfl
  exact Fetched.change step o e.writes fun z ne =>
    e.agrees.agree (.reg z) (by change _ ∉ [Component.reg 7,.flags,.rip]; simp; exact ne) rfl

private theorem waitYes (o : Ordinary r) (h : Reached r k root 0x201c9e) :
    Changed r k root 0x201ca4 9 (1) := by
  letI := binding r k; letI : MemoryLayout Uart.Bus := layout; letI := fetch root; letI := data root
  obtain ⟨_,step,e⟩ := plain h 0x201ca4
    (mov_r32_imm32_rex_effect_step 0x201c9e 0x41 0xb9 (by decide) (by unfold MovImmOpcode; decide) 1)
    (mov_r32_imm32_rex_effect_exact 0x201c9e 0x41 0xb9 (by decide) (by unfold MovImmOpcode; decide) 1) h.pc b201c9e rfl rfl
  exact Fetched.change step o e.writes fun z ne =>
    e.agrees.agree (.reg z) (by change _ ∉ [Component.reg 9,.rip]; simp; exact ne) rfl

private theorem waitYes2 (o : Ordinary r) (h : Reached r k root 0x201ccc) :
    Changed r k root 0x201cd2 9 (1) := by
  letI := binding r k; letI : MemoryLayout Uart.Bus := layout; letI := fetch root; letI := data root
  obtain ⟨_,step,e⟩ := plain h 0x201cd2
    (mov_r32_imm32_rex_effect_step 0x201ccc 0x41 0xb9 (by decide) (by unfold MovImmOpcode; decide) 1)
    (mov_r32_imm32_rex_effect_exact 0x201ccc 0x41 0xb9 (by decide) (by unfold MovImmOpcode; decide) 1) h.pc b201ccc rfl rfl
  exact Fetched.change step o e.writes fun z ne =>
    e.agrees.agree (.reg z) (by change _ ∉ [Component.reg 9,.rip]; simp; exact ne) rfl

private theorem waitNext (o : Ordinary r) (h : Reached r k root 0x201d08) :
    Changed r k root 0x201d0c 0 (R r k 13 + 1) ∧
    flags (stage r (k+1)) = flags (stage r k) := by
  letI := binding r k; letI : MemoryLayout Uart.Bus := layout; letI := fetch root; letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x201d0c
    (lea_r64_effect_step 0x201d08 0x49 (by decide) 0 (.base 13 (.d8 1)) (by decide) rfl rfl)
    (lea_r64_effect_exact 0x201d08 0x49 (by decide) 0 (.base 13 (.d8 1)) (by decide) rfl rfl) h.pc b201d08 rfl rfl
  refine ⟨?_,?_⟩
  · exact Fetched.change step o e.writes fun z ne =>
      e.agrees.agree (.reg z) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl
  · rw [(Fetched.result step o).next o]
    exact e.agrees.agree .flags (by simp) rfl

private theorem waitError (o : Ordinary r) (h : Reached r k root 0x201cdd) :
    Changed r k root 0x201ce4 0 (0xfffffffffffffff2) ∧
    flags (stage r (k+1)) = flags (stage r k) := by
  letI := binding r k; letI : MemoryLayout Uart.Bus := layout; letI := fetch root; letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x201ce4
    (mov_r64_imm32_effect_step 0x201cdd 0x48 0xc0 (by decide) rfl rfl 0xfffffff2)
    (mov_r64_imm32_effect_exact 0x201cdd 0x48 0xc0 (by decide) rfl rfl 0xfffffff2) h.pc b201cdd rfl rfl
  refine ⟨?_,?_⟩
  · exact Fetched.change step o e.writes fun z ne =>
      e.agrees.agree (.reg z) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl
  · rw [(Fetched.result step o).next o]
    exact e.agrees.agree .flags (by simp) rfl

private theorem waitSelect (o : Ordinary r) (h : Reached r k root 0x201ce4) :
    Changed r k root 0x201ce8 7 (if cc (stage r k) 5 then R r k 0 else R r k 7) ∧
    flags (stage r (k+1)) = flags (stage r k) := by
  letI := binding r k; letI : MemoryLayout Uart.Bus := layout; letI := fetch root; letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x201ce8
    (cmov_r64_r64_effect_step 0x201ce4 5 0x48 (by decide) 0xf8 rfl (cc (stage r k) 5))
    (cmov_r64_r64_effect_exact 0x201ce4 5 0x48 (by decide) 0xf8 rfl (cc (stage r k) 5)) ⟨h.pc,rfl⟩ b201ce4 rfl rfl
  refine ⟨?_,?_⟩
  · exact Fetched.change step o e.writes fun z ne =>
      e.agrees.agree (.reg z) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl
  · rw [(Fetched.result step o).next o]
    exact e.agrees.agree .flags (by simp) rfl

private theorem waitFlag (o : Ordinary r) (h : Reached r k root 0x201d24) :
    Retained r k root 0x201d28 ∧
    cc (stage r (k+1)) 4 = decide (((R r k 14).setWidth 8 &&& 1) = 0) := by
  letI := binding r k; letI : MemoryLayout Uart.Bus := layout; letI := fetch root; letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x201d28
    (test_r8_imm8_effect_step 0x201d24 0x41 0xc6 1 (by decide) rfl rfl)
    (test_r8_imm8_effect_exact 0x201d24 0x41 0xc6 1 (by decide) rfl rfl) h.pc b201d24 rfl rfl
  have hf : (testFlags ((R r k 14).setWidth 8 &&& 1)).Allows (flags t) := e.flags
  refine ⟨Fetched.keep step o (fun j => e.agrees.agree (.reg j) (by simp) rfl),?_⟩
  rw [cc,(Fetched.result step o).next o]; exact testFlags_zf hf

def waitSp (base : Word) := base-40
def optionAddr (base : Word) := base-8-8
def pidAddr (base : Word) := base-8-8-8
def callerAddr (base : Word) := base-8-8-8-8
def statusAddr (base : Word) := base-8+4

theorem waitLocal (sp : Word) :
    waitSp (sysFrame sp) = sysFrame sp-8-8-8-8-8 ∧
    sp-8 + 0xffffffffffffffc8 = optionAddr (sysFrame sp) ∧
    sp-8 + 0xffffffffffffffc0 = pidAddr (sysFrame sp) ∧
    sp-8 + 0xffffffffffffffb8 = callerAddr (sysFrame sp) ∧
    sp-8 + 0xffffffffffffffd4 = statusAddr (sysFrame sp) := by
  simp only [waitSp,sysFrame,optionAddr,pidAddr,callerAddr,statusAddr,BitVec.sub_eq_add_neg,
    BitVec.add_assoc]
  exact ⟨congrArg (sp + ·) (by decide),congrArg (sp + ·) (by decide),congrArg (sp + ·) (by decide),
    congrArg (sp + ·) (by decide),congrArg (sp + ·) (by decide)⟩

theorem waitSpace {m : Ram} (room : Space m (sysFrame sp) 17) :
    Space m (waitSp (sysFrame sp)) 12 := by
  rw [(waitLocal sp).1]; exact room.rest.rest.rest.rest.rest

theorem waitBounds {m : Ram} (room : Space m (sysFrame sp) 17) :
    (waitSp (sysFrame sp)).toNat + 40 = (sysFrame sp).toNat ∧
    (statusAddr (sysFrame sp)).toNat + 4 = (sysFrame sp).toNat ∧
    (optionAddr (sysFrame sp)).toNat + 16 = (sysFrame sp).toNat ∧
    (pidAddr (sysFrame sp)).toNat + 24 = (sysFrame sp).toNat ∧
    (callerAddr (sysFrame sp)).toNat + 32 = (sysFrame sp).toNat ∧
    0x1200000 ≤ (waitSp (sysFrame sp)).toNat ∧ (sysFrame sp).toNat ≤ 0x1600000 := by
  have a := Direct.stackBelow room.fst
  have b := Direct.stackBelow room.rest.fst
  have c := Direct.stackBelow room.rest.rest.fst
  have d := Direct.stackBelow room.rest.rest.rest.fst
  have e := Direct.stackBelow room.rest.rest.rest.rest.fst
  have := room.rest.rest.rest.rest.fst.lo
  have := room.fst.hi
  rw [(waitLocal sp).1]
  unfold statusAddr optionAddr pidAddr callerAddr
  rw [show (sysFrame sp-8 + 4).toNat = (sysFrame sp-8).toNat + 4 from
    small_add (a := sysFrame sp-8) (i := 4) (by omega)]
  omega

private theorem storeLocal (o : Ordinary r) (h : Reached r k root p) (src : BitVec 3)
    (disp : BitVec 8) (part : Slice p (0x48 :: 0x89 :: (AddrMode.base 5 (.d8 disp)).modrm src :: (AddrMode.base 5 (.d8 disp)).tail))
    (eq : R r k 5 + disp.signExtend 64 = a) (cell : Cell (M r k) a) :
    SavedField r k root (p+4) a (R r k (gprNumber 0 0 src)) := by
  obtain ⟨d,v,_,_,g,f⟩ := Trap.store64Step o h 0x48 (by decide) (.base 5 (.d8 disp))
    (by simp [AddrMode.Valid]; decide) rfl rfl src part (dst := a) eq cell.writable cell.hi
  exact ⟨d,g,f,memLoad_after_store_self v cell.hi (by decide) (by decide)⟩

private theorem local32 (o : Ordinary r) (h : Reached r k root p) (src : BitVec 3)
    (am : AddrMode) (hv : am.Valid) (hx : am.rexX = 0) (hb : am.rexB = 0)
    (part : Slice p (0x89 :: am.modrm src :: am.tail))
    {dst : Word} (haddr : am.addr (stage r k) (p + BitVec.ofNat 64 (2 + am.tail.length)) = dst)
    (wr : Writable (M r k) dst 4) (hi : dst.toNat + 4 ≤ 0x1600000) :
    let v := lo (stage r k) (gprNumber 0 0 src)
    Reached r (k+1) root (p + BitVec.ofNat 64 (2 + am.tail.length)) ∧
    (∀ x : Word, x.toNat < 0x1600000 →
      (M r (k+1))[x]? = (memStore (M r k) dst v)[x]?) ∧
    NoIssue r k ∧ Held r k (k+1) ∧ (∀ j, R r (k+1) j = R r k j) ∧
    Flow r k (k+1) (RangeMask dst 4) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  let wr' : Writable (stage r k).external.ram dst 4 := by rw [stage_ram]; exact wr
  rw [← haddr] at wr'
  obtain ⟨t, st⟩ := store h (p + BitVec.ofNat 64 (2 + am.tail.length))
    (lo (stage r k) (gprNumber 0 0 src)) wr'
    (mov_m32_r32_low_effect_step_data p src am hv hx hb)
    (mov_m32_r32_low_effect_exact_data p src am hv hx hb)
    ⟨h.pc, wr'.valid root⟩ part (Lift.applyWrites_mem_external _ _ _) rfl
    (by intro j; simp [movM32R32LowEffect])
  rw [haddr] at st
  have eff : EffectAt r k root t (p + BitVec.ofNat 64 (2 + am.tail.length)) dst
      (lo (stage r k) (gprNumber 0 0 src)) := st.toWriteEdge
  have res : quietResult r k t := eff.processor o.booted
  have hAfter := Pipes.afterStore o.booted h.covered eff
  have hQuiet := eff.noIssue o.booted hi
  have hHeld := eff.held o h.covered hi
  have hFrame : ∀ y : Word, Protected y → ¬ (dst.toNat ≤ y.toNat ∧ y.toNat < dst.toNat + 4) →
      (r.state (k+1)).cpu.external[y]? = (r.state k).cpu.external[y]? := by
    intro y hy nP
    rcases hy with low | high
    · rw [hAfter y low]
      refine memStore_getElem?_of_ne _ _ _ _ fun j hj eq => ?_
      have ba := Pipes.small_add (a := dst) (i := j) (by omega)
      rw [eq] at ba; exact nP ⟨by omega, by omega⟩
    · exact hHeld.ram y high
  refine ⟨res.atNext o st.ready st.pc h.covered, hAfter, hQuiet, hHeld, fun j => by
    change (stage r (k+1)).GPR[j.toNat] = (stage r k).GPR[j.toNat]
    rw [res.next o]; exact st.regs j, ?_⟩
  refine ⟨Nat.le_succ _, fun j lo hiJ => by rw [show j = k by omega]; exact hQuiet, hHeld.fixed,
    fun j lo hiJ y ylo nP => by rw [show j = k by omega]; exact hFrame y (.inl (by omega)) nP,
    hFrame, ?_⟩
  intro y hy hlive
  rcases hy with low | high
  · rw [hAfter y low]; exact memStore_isSome _ _ _ _ hlive
  · rw [hHeld.ram y high]; exact hlive

open Startup Startup.Window
open Transfer (userByte Resident InvalidUserSpan BulkRow homeOf userAt keptTables)
variable {buf : Word}

def WaitMemory (r : KernelRun) (k : Nat) (root : Word) (who : Slot) (buf : Word) :=
  InvalidUserSpan (M r k) who buf 4 true ∨
  ∃ live : Present, Direct.Mapped r k root ∧ BulkRow who (M r k) ∧ Sparse (homeOf who) live (M r k) ∧
    Span live buf.toNat 4 ∧ Resident (M r k) who buf 4

theorem WaitMemory.stack (w : WaitMemory r k root slot buf) (f : Flow r k l (StackPart sp))
    (hi : sp.toNat ≤ 0x1600000) : WaitMemory r l root slot buf := by
  have static := (Transfer.stackStatic f).frame
  have high := Transfer.stackHigh f hi
  rcases w with bad|⟨live,map,row,tab,span,res⟩
  · exact .inl (bad.keep (by decide) static high.ram)
  exact .inr ⟨live,map.keep high,row.move static,keptTables high.ram tab,span,res.move span high.ram⟩

def StatusCopy (r : KernelRun) (k l : Nat) (s : Slot) (buf src : Word) :=
  (R r l 0 = 0xfffffffffffffff2 ∧ InvalidUserSpan (M r k) s buf 4 true ∧ Flow r k l (StackPart (R r k 4))) ∨
  (R r l 0 = 0 ∧ ∀ i < 4, (M r l)[userByte s buf i]? = (M r k)[src + num i]?)

def WaitCopyWrites (sp : Word) (x : Word) := StackPart sp x ∨ 2^32 ≤ x.toNat

theorem copyWaitStatus (o : Ordinary r)
    (a : AtCall r k root 0x205b90 ret sp (proc slot) buf p 4)
    (low : ret.toNat < 2^32) (room : Space (M r k) sp 11)
    (src : Writable (M r k) p 4) (lo : sp.toNat + 8 ≤ p.toNat) (hi : p.toNat + 4 ≤ 0x1600000)
    (w : WaitMemory r k root slot buf) :
    ∃ l, Pipes.Back r k l root ret sp ∧ Flow r k l (WaitCopyWrites sp) ∧ StatusCopy r k l slot buf p := by
  have base := a.cell.lo
  rcases w with bad|⟨live,map,row,tab,span,res⟩
  · obtain ⟨back,ans,f⟩ := Transfer.copyToUserFault (n := 4) o a low room (by decide)
      (by unfold Harness.chunkMax; decide) bad
    exact ⟨_,back,f.allow fun _ => Or.inl,.inl ⟨ans,bad,by unfold R; rw [a.ptr]; exact f⟩⟩
  let source := fun i => p + num i
  have place : ∀ i < 4, Direct.StatusSource (source i) := by
    intro i lt; unfold Direct.StatusSource source num; rw [small_add (by omega)]; omega
  have batch : Direct.StatusBatch (M r k) source (userByte slot buf) 4 := by
    refine ⟨⟨place,fun i lt => src.live i lt,?_⟩,Transfer.user_range slot span res,?_,
      fun _ i _ j => Transfer.userByte_inj slot span i j⟩
    · intro i lt
      have := (place 0 (by decide)).2
      have := (place i lt).2
      unfold Direct.virtualAt
      rw [ite_eq_left (by omega),ite_eq_left (by omega)]
      simp [source,num]
    · intro i il j jl eq
      have := (place i il).2
      have := (Transfer.userByte_bounds slot span jl).1
      rw [eq] at *; omega
  have begins : Transfer.Begins true (userAt (homeOf slot) buf) p source (userByte slot buf) := by
    constructor
    · have low' := (place 0 (by decide)).2
      rw [Direct.virtualAt,ite_eq_left (by omega)]
      change p + 0 = p; exact BitVec.add_zero _
    · simp only [↓reduceIte,Transfer.userByte_zero]
  obtain ⟨back,ans,moved⟩ := Transfer.statusProcedure (d := true) (hub := p) o a low room map row
    tab span (by decide) (by unfold Harness.chunkMax; decide) batch begins
  refine ⟨_,back,moved.flow.allow ?_,.inr ⟨ans,?_⟩⟩
  · rintro x (stk|⟨i,il,rfl⟩)
    · exact .inl stk
    · exact .inr (Transfer.userByte_bounds slot span il).1
  · intro i il
    exact moved.copied i il (by unfold source num StackPart; rw [small_add (by omega)]; omega)

def WaitMatch (m : Ram) (caller s : Slot) (pid : BitVec 32) :=
  memLoad m (field s 688) 32 ≠ 0 ∧ IsChild m s caller ∧
    (nonPositive pid = true ∨ memLoad m (field s 692) 32 = pid)

def WaitZombie (m : Ram) (caller s : Slot) (pid : BitVec 32) :=
  WaitMatch m caller s pid ∧ memLoad m (field s 688) 32 = 3

def WaitSeen (m : Ram) (caller : Slot) (pid : BitVec 32) (n : Nat) :=
  ∃ s : Slot, s.val < n ∧ WaitMatch m caller s pid

def NoZombie (m : Ram) (caller : Slot) (pid : BitVec 32) (n : Nat) :=
  ∀ s : Slot, s.val < n → ¬ WaitZombie m caller s pid

private theorem waitProbe (o : Ordinary r) (h : Reached r k root 0x201c80)
    (bx : R r k 3 = field s 688) (caller : R r k 12 = proc slot) (live : LiveTables (M r k)) :
    ∃ l, Still r k l ∧ (∀ z, z ≠ 0 → z ≠ 1 → z ≠ 2 → R r l z = R r k z) ∧
      (R r l 0).setWidth 8 = 1 ∧ lo (stage r l) 1 = D r k (field s 688) 32 ∧
      ((WaitMatch (M r k) slot s (lo (stage r k) 6) ∧ Reached r l root 0x201c9e) ∨
       (¬ WaitMatch (M r k) slot s (lo (stage r k) 6) ∧ Reached r l root 0x201d00)) := by
  have := fieldNat s (j := 688) (by decide)
  have := fieldNat s (j := 692) (by decide)
  have := fieldNat s (j := 696) (by decide)
  have := fieldNat slot (j := 692) (by decide)
  have u1 := load32LowStep o h 1 (.base 3 .none) (by decide) rfl rfl b201c80 (a := field s 688)
    (by change R r k 3 + 0#64 = _; rw [bx,BitVec.add_zero]) (live.backed (by omega) (by omega))
  have u2 := markWait o u1.dest
  obtain ⟨u3,f3⟩ := test32SelfStep o u2.dest 0xc9 rfl rfl b201c84
  have cx : lo (stage r (k+2)) 1 = D r k (field s 688) 32 :=
    readLo ((u2.other 1 (by decide)).trans u1.val)
  have cond : cc (stage r (k+3)) 4 = decide (D r k (field s 688) 32 = 0) := by rw [←cx]; exact f3
  have u4 := cond8 o u3.dest 4 0x78 _ cond b201c86 (by decide)
  have d4 := u4.dest
  have s4 := ((u1.still.trans u2.still).trans u3.still).trans u4.still
  have g4 : ∀ z, z ≠ 0 → z ≠ 1 → R r (k+4) z = R r k z := fun z n0 n1 =>
    (u4.regs z).trans ((u3.regs z).trans ((u2.other z n0).trans (u1.other z n1)))
  have al : (R r (k+4) 0).setWidth 8 = 1 := by
    unfold R; rw [u4.regs,u3.regs,u2.val,setWidth_mergeGPR8]
  have cx' : lo (stage r (k+4)) 1 = D r k (field s 688) 32 := by
    unfold lo; rw [u4.regs,u3.regs]; exact cx
  by_cases z : D r k (field s 688) 32 = 0
  · rw [decide_eq_true z] at d4
    exact ⟨_,s4,fun j n0 n1 _ => g4 j n0 n1,al,cx',.inr ⟨fun w => w.1 z,d4⟩⟩
  rw [decide_eq_false z] at d4
  have u5 := load32LowStep o d4 2 (.base 3 (.d8 8)) (by decide) rfl rfl b201c88
    (a := field s 696) (by
      change R r (k+4) 3 + 8 = _; rw [g4 3 (by decide) (by decide),bx]
      exact (by decide : ∀ i : Slot, field i 688 + 8 = field i 696) s)
    ((live.flow (P := Headers) (.plain s4)).backed (by omega) (by omega))
  have s5 := s4.trans u5.still
  obtain ⟨u6,f6⟩ := cmpRM32Rex o u5.dest 0x41 (by decide) 2 (.sib 12 none 0 (.d32 692))
    (by decide) rfl rfl b201c8b (a := field slot 692) (by
      have p12 := (u5.other 12 (by decide)).trans ((g4 12 (by decide) (by decide)).trans caller)
      change reg (stage r (k+5)) 12 + 692 = _
      rw [p12]; exact procPlus slot)
    ((live.flow (P := Headers) (.plain s5)).backed (by omega) (by omega))
  have test : cc (stage r (k+6)) 5 = decide (D r k (field s 696) 32 ≠ D r k (field slot 692) 32) := by
    have dx : lo (stage r (k+5)) 2 = D r k (field s 696) 32 :=
      (readLo u5.val).trans (stillMemLoadEq s4 _ _ (by omega))
    rw [←dx,←stillField s5 slot (off := 692) (n := 32) (by decide) (by decide)]
    exact cmpUnequal f6
  have u7 := cond8 o u6.dest 5 0x6b _ test b201c93 (by decide)
  have d7 := u7.dest
  have s7 := (s5.trans u6.still).trans u7.still
  have g7 : ∀ z, z ≠ 0 → z ≠ 1 → z ≠ 2 → R r (k+7) z = R r k z := fun j n0 n1 n2 =>
    (u7.regs j).trans ((u6.regs j).trans ((u5.other j n2).trans (g4 j n0 n1)))
  have al7 : (R r (k+7) 0).setWidth 8 = 1 := by
    unfold R; rw [u7.regs,u6.regs,u5.other 0 (by decide)]; exact al
  have cx7 : lo (stage r (k+7)) 1 = D r k (field s 688) 32 := by
    unfold lo; rw [u7.regs,u6.regs,u5.other 1 (by decide)]; exact cx'
  by_cases child : D r k (field s 696) 32 = D r k (field slot 692) 32
  case neg =>
    rw [decide_eq_true child] at d7
    exact ⟨_,s7,g7,al7,cx7,.inr ⟨fun w => child w.2.1,d7⟩⟩
  rw [decide_eq_false (Not.intro fun ne => ne child)] at d7
  obtain ⟨u8,f8⟩ := waitPid o d7
  have arg : lo (stage r (k+7)) 6 = lo (stage r k) 6 :=
    congrArg (BitVec.setWidth 32) (g7 6 (by decide) (by decide) (by decide))
  rw [arg] at f8
  have u9 := cond8 o u8.dest 14 5 _ f8 b201c97 (by decide)
  have d9 := u9.dest
  have s9 := (s7.trans u8.still).trans u9.still
  have g9 : ∀ z, z ≠ 0 → z ≠ 1 → z ≠ 2 → R r (k+9) z = R r k z := fun j n0 n1 n2 =>
    (u9.regs j).trans ((u8.regs j).trans (g7 j n0 n1 n2))
  have al9 : (R r (k+9) 0).setWidth 8 = 1 := by unfold R; rw [u9.regs,u8.regs]; exact al7
  have cx9 : lo (stage r (k+9)) 1 = D r k (field s 688) 32 := by
    unfold lo; rw [u9.regs,u8.regs]; exact cx7
  cases any : nonPositive (lo (stage r k) 6) with
  | true =>
    rw [any] at d9
    exact ⟨_,s9,g9,al9,cx9,.inl ⟨⟨z,child,.inl any⟩,d9⟩⟩
  | false =>
    rw [any] at d9
    obtain ⟨u10,f10⟩ := cmpMR32 o d9 6 (.base 3 (.d8 4)) (by decide) rfl rfl b201c99
      (a := field s 692) (by
        change R r (k+9) 3 + 4 = _; rw [g9 3 (by decide) (by decide) (by decide),bx]
        exact (by decide : ∀ i : Slot, field i 688 + 4 = field i 692) s)
      ((live.flow (P := Headers) (.plain s9)).backed (by omega) (by omega))
    have check : cc (stage r (k+10)) 5 = decide (D r k (field s 692) 32 ≠ lo (stage r k) 6) := by
      have pid : lo (stage r (k+9)) 6 = lo (stage r k) 6 :=
        congrArg (BitVec.setWidth 32) (g9 6 (by decide) (by decide) (by decide))
      rw [←pid,←stillField s9 s (off := 692) (n := 32) (by decide) (by decide)]
      exact cmpUnequal f10
    have u11 := cond8 o u10.dest 5 0x62 _ check b201c9c (by decide)
    have d11 := u11.dest
    refine ⟨_,(s9.trans u10.still).trans u11.still,fun j n0 n1 n2 =>
      (u11.regs j).trans ((u10.regs j).trans (g9 j n0 n1 n2)),?_,?_,?_⟩
    · unfold R; rw [u11.regs,u10.regs]; exact al9
    · unfold lo; rw [u11.regs,u10.regs]; exact cx9
    · by_cases eq : D r k (field s 692) 32 = lo (stage r k) 6
      · rw [decide_eq_false (Not.intro fun ne => ne eq)] at d11
        exact .inl ⟨⟨z,child,.inr eq⟩,d11⟩
      rw [decide_eq_true eq] at d11
      exact .inr ⟨fun w => w.2.2.elim (fun v => by rw [v] at any; contradiction) eq,d11⟩

def waitOff (n : Nat) := num (0x20d210 + 912*n + 688)

private theorem waitAdvance (o : Ordinary r) (h : Reached r k root 0x201d00)
    (al : (R r k 0).setWidth 8 = 1)
    (ix : R r k 13 = num s.val) (bx : R r k 3 = field s 688) :
    Reached r (k+9) root (if s.val+1 = 16 then 0x201d24 else 0x201c80) ∧ Still r k (k+9) ∧
    (∀ z, z ≠ 0 → z ≠ 3 → z ≠ 13 → z ≠ 14 → R r (k+9) z = R r k z) ∧
    R r (k+9) 13 = num (s.val+1) ∧ R r (k+9) 3 = waitOff (s.val+1) ∧
    (R r (k+9) 14).setWidth 8 = (if s.val+1 = 16 then 1 else 0) := by
  obtain ⟨u1,f1⟩ := test8SelfStep o h 0xc0 rfl (by decide) (by decide) rfl b201d00
  have no : cc (stage r (k+1)) 4 = false := by
    rw [f1]; change decide ((R r k 0).setWidth 8 = 0) = _; rw [al]; rfl
  have u2 := cond8 o u1.dest 4 0x20 false no b201d02 (by decide)
  obtain ⟨u3,f3⟩ := Dispatch.cmp64Imm8Step o u2.dest 0x49 0xfd 15 (by decide) rfl rfl b201d04
  obtain ⟨u4,f4⟩ := waitNext o u3.dest
  have limit : cc (stage r (k+4)) 3 = decide (s.val+1 = 16) := by
    rw [cc,f4,f3,condHolds_3,Refine.cmpSpec_CF]
    have val : reg (stage r (k+2)) 13 = num s.val := (u2.regs 13).trans ((u1.regs 13).trans ix)
    change (!decide ((reg (stage r (k+2)) 13).toNat < 15)) = _
    rw [val]; exact (by decide : ∀ i : Slot, (!decide ((num i.val).toNat < 15)) =
      decide (i.val+1 = 16)) s
  have u5 := setccRexStep o u4.dest 3 0x41 0xc6 (by decide) rfl _ limit b201d0c
  have u6 := incWait o u5.dest
  have u7 := mov64RRStep o u6.dest 0x49 0xc5 (by decide) rfl b201d17
  have next : reg (stage r (k+7)) 0 = num (s.val+1) := by
    rw [u7.other 0 (by decide),u6.other 0 (by decide),u5.other 0 (by decide),u4.val]
    have v : R r (k+3) 13 = num s.val := (u3.regs 13).trans ((u2.regs 13).trans ((u1.regs 13).trans ix))
    rw [v]; exact (by decide : ∀ i : Slot, num i.val + 1 = num (i.val+1)) s
  obtain ⟨u8,f8⟩ := Dispatch.cmp64Imm8Step o u7.dest 0x48 0xf8 16 (by decide) rfl rfl b201d1a
  have cond : cc (stage r (k+8)) 5 = decide (s.val+1 ≠ 16) := by
    rw [cmp64Ne f8]; change decide (reg (stage r (k+7)) 0 ≠ 16) = _
    rw [next]; exact (by decide : ∀ i : Slot, decide (num (i.val+1) ≠ 16) = decide (i.val+1 ≠ 16)) s
  have u9 := cond32 o u8.dest 5 0xffffff5c _ cond b201d1e (by decide)
  refine ⟨?_,((((((((u1.still.trans u2.still).trans u3.still).trans u4.still).trans u5.still).trans u6.still).trans u7.still).trans u8.still).trans u9.still),?_,?_,?_,?_⟩
  · have d := u9.dest
    change Reached r (k+9) root (if decide (s.val+1 ≠ 16) then 0x201c80 else 0x201d24) at d
    by_cases e : s.val+1 = 16 <;> simpa [e] using d
  · intro z n0 n3 n13 n14; unfold R
    rw [u9.regs z, u8.regs z, u7.other z n13, u6.other z n3, u5.other z n14, u4.other z n0, u3.regs z, u2.regs z, u1.regs z]
  · unfold R; rw [u9.regs,u8.regs,←next,u7.other 0 (by decide)]; exact u7.val
  · have v : R r (k+5) 3 = field s 688 := by
      unfold R at bx ⊢; rw [u5.other 3 (by decide), u4.other 3 (by decide), u3.regs 3, u2.regs 3, u1.regs 3,bx]
    unfold R; rw [u9.regs,u8.regs,u7.other 3 (by decide),u6.val,v]
    exact (by decide : ∀ i : Slot, field i 688 + 912 = waitOff (i.val+1)) s
  · unfold R; rw [u9.regs,u8.regs,u7.other 14 (by decide),u6.other 14 (by decide)]
    erw [u5.val,setWidth_mergeGPR8]; simp

private theorem waitCheck (o : Ordinary r) (h : Reached r k root 0x201c9e)
    {state : BitVec 32} (cx : lo (stage r k) 1 = state) :
    Reached r (k+3) root (if state = 3 then 0x201ca9 else 0x201d00) ∧ Still r k (k+3) ∧
    (∀ z, z ≠ 9 → R r (k+3) z = R r k z) ∧ R r (k+3) 9 = 1 := by
  have v := waitYes o h
  obtain ⟨c,f⟩ := cmp32Imm8Step o v.dest 0xf9 3 rfl rfl b201ca4
  have cond : cc (stage r (k+2)) 5 = decide (state ≠ 3) := by
    have val : lo (stage r (k+1)) 1 = state :=
      (congrArg (BitVec.setWidth 32) (v.other 1 (by decide))).trans cx
    rw [←val]; exact cmpUnequal f
  have b := cond8 o c.dest 5 0x57 _ cond b201ca7 (by decide)
  refine ⟨?_,(v.still.trans c.still).trans b.still,fun z n9 =>
    (b.regs z).trans ((c.regs z).trans (v.other z n9)),(b.regs 9).trans ((c.regs 9).trans v.val)⟩
  have d := b.dest
  change Reached r (k+3) root (if decide (state ≠ 3) then 0x201d00 else 0x201ca9) at d
  by_cases e : state = 3 <;> simpa [e] using d

private theorem waitVisit (o : Ordinary r) (h : Reached r k root 0x201c80)
    (bx : R r k 3 = field s 688) (caller : R r k 12 = proc slot) (live : LiveTables (M r k)) :
    ∃ l, Still r k l ∧ (∀ z, z ≠ 0 → z ≠ 1 → z ≠ 2 → z ≠ 9 → R r l z = R r k z) ∧
      (R r l 0).setWidth 8 = 1 ∧
      (lo (stage r l) 9 ≠ 0 ↔ lo (stage r k) 9 ≠ 0 ∨ WaitMatch (M r k) slot s (lo (stage r k) 6)) ∧
      ((WaitZombie (M r k) slot s (lo (stage r k) 6) ∧ Reached r l root 0x201ca9) ∨
       (¬ WaitZombie (M r k) slot s (lo (stage r k) 6) ∧ Reached r l root 0x201d00)) := by
  obtain ⟨j,st,g,al,cx,br⟩ := waitProbe o h bx caller live
  rcases br with ⟨yes,d⟩|⟨no,d⟩
  · obtain ⟨dest,f,keep,r9⟩ := waitCheck o d cx
    refine ⟨_,st.trans f,fun z n0 n1 n2 n9 => (keep z n9).trans (g z n0 n1 n2),
      (congrArg (BitVec.setWidth 8) (keep 0 (by decide))).trans al,?_,?_⟩
    · change (R r (j+3) 9).setWidth 32 ≠ 0 ↔ _
      rw [r9]; exact ⟨fun _ => .inr yes,fun _ => by decide⟩
    · by_cases eq : D r k (field s 688) 32 = 3
      · rw [ite_eq_left eq] at dest; exact .inl ⟨⟨yes,eq⟩,dest⟩
      rw [ite_eq_right eq] at dest; exact .inr ⟨fun w => eq w.2,dest⟩
  · refine ⟨j,st,fun z n0 n1 n2 _ => g z n0 n1 n2,al,?_,.inr ⟨fun w => no w.1,d⟩⟩
    have same : lo (stage r j) 9 = lo (stage r k) 9 :=
      congrArg (BitVec.setWidth 32) (g 9 (by decide) (by decide) (by decide))
    rw [same]; simp only [no,or_false]

structure WaitRegs (r : KernelRun) (k : Nat) (sp buf : Word) (slot : Slot) (pid : BitVec 32) : Prop where
  rsp : R r k 4 = waitSp (sysFrame sp)
  bp : R r k 5 = sp-8
  caller : R r k 12 = proc slot
  buffer : R r k 15 = buf
  arg : lo (stage r k) 6 = pid

private theorem waitScan {j k : Nat} {pid : BitVec 32} (o : Ordinary r)
    (live : LiveTables (M r j)) (n : Nat) (hn : n ≤ 16)
    (fromJ : Still r j k) (args : WaitRegs r k sp buf slot pid)
    (h : Reached r k root (if n = 16 then 0x201d24 else 0x201c80))
    (ix : R r k 13 = num n) (bx : R r k 3 = waitOff n)
    (flag : (R r k 14).setWidth 8 = if n = 16 then 1 else 0)
    (seen : lo (stage r k) 9 ≠ 0 ↔ WaitSeen (M r j) slot pid n)
    (prev : NoZombie (M r j) slot pid n) :
    ∃ l, Still r j l ∧ WaitRegs r l sp buf slot pid ∧
      ((NoZombie (M r j) slot pid 16 ∧ Reached r l root 0x201d24 ∧
         (R r l 14).setWidth 8 = 1 ∧ (lo (stage r l) 9 ≠ 0 ↔ WaitSeen (M r j) slot pid 16)) ∨
       ∃ s, NoZombie (M r j) slot pid s.val ∧ WaitZombie (M r j) slot s pid ∧
        Reached r l root 0x201ca9 ∧ R r l 3 = field s 688 ∧ (R r l 14).setWidth 8 = 0) := by
  by_cases last : n = 16
  · subst n; exact ⟨k,fromJ,args,.inl ⟨prev,h,flag,seen⟩⟩
  have lt : n < 16 := by omega
  let s : Slot := ⟨n,lt⟩
  simp only [last,↓reduceIte] at h flag
  obtain ⟨m,st,g,al,seen',br⟩ := waitVisit (s := s) o h bx args.caller
    (live.flow (P := Headers) (.plain fromJ))
  have eq : WaitMatch (M r k) slot s (lo (stage r k) 6) ↔ WaitMatch (M r j) slot s pid := by
    unfold WaitMatch IsChild
    rw [args.arg,stillMemLoadEq fromJ _ _ (by have := fieldNat s (j := 688) (by decide); omega),
      stillMemLoadEq fromJ _ _ (by have := fieldNat s (j := 696) (by decide); omega),
      stillMemLoadEq fromJ _ _ (by have := fieldNat slot (j := 692) (by decide); omega),
      stillMemLoadEq fromJ _ _ (by have := fieldNat s (j := 692) (by decide); omega)]
  have eqZ : WaitZombie (M r k) slot s (lo (stage r k) 6) ↔ WaitZombie (M r j) slot s pid :=
    and_congr eq (by unfold M; rw [stillMemLoadEq fromJ _ _
      (by have := fieldNat s (j := 688) (by decide); omega)])
  have gm : WaitRegs r m sp buf slot pid :=
    ⟨(g 4 (by decide) (by decide) (by decide) (by decide)).trans args.rsp,
     (g 5 (by decide) (by decide) (by decide) (by decide)).trans args.bp,
     (g 12 (by decide) (by decide) (by decide) (by decide)).trans args.caller,
     (g 15 (by decide) (by decide) (by decide) (by decide)).trans args.buffer,
     (congrArg (BitVec.setWidth 32) (g 6 (by decide) (by decide) (by decide) (by decide))).trans args.arg⟩
  have base : R r m 3 = field s 688 := (g 3 (by decide) (by decide) (by decide) (by decide)).trans bx
  rcases br with ⟨yes,d⟩ | ⟨no,d⟩
  · exact ⟨_,fromJ.trans st,gm,.inr ⟨s,prev,eqZ.mp yes,d,base,
      (congrArg (BitVec.setWidth 8) (g 14 (by decide) (by decide) (by decide) (by decide))).trans flag⟩⟩
  obtain ⟨dest,tail,w,ix',bx',flag'⟩ := waitAdvance o d al
    ((g 13 (by decide) (by decide) (by decide) (by decide)).trans ix) base
  have prev' : NoZombie (M r j) slot pid (n+1) := by
    intro t ht
    by_cases e : t.val = n
    · have id : t = s := Fin.ext e
      rw [id]; exact fun v => no (eqZ.mpr v)
    exact prev t (by omega)
  have args' : WaitRegs r (m+9) sp buf slot pid :=
    ⟨(w 4 (by decide) (by decide) (by decide) (by decide)).trans gm.rsp,
     (w 5 (by decide) (by decide) (by decide) (by decide)).trans gm.bp,
     (w 12 (by decide) (by decide) (by decide) (by decide)).trans gm.caller,
     (w 15 (by decide) (by decide) (by decide) (by decide)).trans gm.buffer,
     (congrArg (BitVec.setWidth 32) (w 6 (by decide) (by decide) (by decide) (by decide))).trans gm.arg⟩
  have seenNext : lo (stage r (m+9)) 9 ≠ 0 ↔ WaitSeen (M r j) slot pid (n+1) := by
    have e : lo (stage r (m+9)) 9 = lo (stage r m) 9 :=
      congrArg (BitVec.setWidth 32) (w 9 (by decide) (by decide) (by decide) (by decide))
    rw [e,seen',seen,eq]
    constructor
    · rintro (⟨t,ht,ok⟩|ok)
      · exact ⟨t,by omega,ok⟩
      · exact ⟨s,Nat.lt_succ_self _,ok⟩
    · rintro ⟨t,ht,ok⟩
      by_cases a : t.val = n
      · have id : t = s := Fin.ext a
        exact .inr (id ▸ ok)
      exact .inl ⟨t,by omega,ok⟩
  exact waitScan o live (n+1) lt ((fromJ.trans st).trans tail) args' dest ix' bx' flag' seenNext prev'
termination_by 16-n

def waitPending (options : Word) : Word :=
  if options.getLsbD 0 then 0 else 0x4000000000000000

theorem waitPending_eq (options : Word) :
    ((~~~(options.setWidth 32) &&& 1).setWidth 64 <<< 62) = waitPending options := by
  have v : (~~~(options.setWidth 32) &&& 1) = if options.getLsbD 0 then 0#32 else 1#32 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    by_cases eq : i = 0
    · subst i; cases h : options.getLsbD 0 <;> simp [h] <;> simpa using h
    have bit : (1#32).getLsbD i = false :=
      (by decide : ∀ j : Fin 32, j.val ≠ 0 → (1#32).getLsbD j.val = false) ⟨i,hi⟩ eq
    cases h : options.getLsbD 0 <;> simp [bit]
  rw [v,waitPending]; cases options.getLsbD 0 <;> decide

private theorem waitNone {options : Word} {any : Prop}
    (o : Ordinary r) (h : Reached r k root 0x201d24) (flag : (R r k 14).setWidth 8 = 1)
    (seen : lo (stage r k) 9 ≠ 0 ↔ any) (bp : R r k 5 = sp-8)
    (opt : Contains (M r k) (optionAddr (sysFrame sp)) options) :
    ∃ l, Reached r l root 0x201d45 ∧ Still r k l ∧ R r l 4 = R r k 4 ∧
      ((¬ any ∧ R r l 7 = 0xfffffffffffffff6) ∨ (any ∧ R r l 7 = waitPending options)) := by
  obtain ⟨u1,f1⟩ := waitFlag o h
  have no : cc (stage r (k+1)) 4 = false := by rw [f1,flag]; rfl
  have u2 := cond8 o u1.dest 4 0x1b false no b201d28 (by decide)
  obtain ⟨u3,f3⟩ := waitAny o u2.dest
  have val : lo (stage r (k+2)) 9 = lo (stage r k) 9 := by unfold lo; rw [u2.regs,u1.regs]
  rw [val] at f3
  have u4 := cond8 o u3.dest 4 0xf _ f3 b201d2d (by decide)
  have d := u4.dest
  have st := ((u1.still.trans u2.still).trans u3.still).trans u4.still
  have g : ∀ z, R r (k+4) z = R r k z :=
    fun z => (u4.regs z).trans ((u3.regs z).trans ((u2.regs z).trans (u1.regs z)))
  by_cases z : lo (stage r k) 9 = 0
  · rw [decide_eq_true z] at d
    have v := Trap.mov64Imm32Step o d 0x48 0xc7 (by decide) rfl rfl 0xfffffff6 b201d3e
    exact ⟨_,v.dest,st.trans v.still,(v.other 4 (by decide)).trans (g 4),
      .inl ⟨fun a => seen.mpr a z,v.val⟩⟩
  rw [decide_eq_false z] at d
  have u5 := Dispatch.load64Step o d 0x48 (by decide) 7 (.base 5 (.d8 0xc8)) (by decide) rfl rfl
    b201d2f (a := optionAddr (sysFrame sp)) (by
      change R r (k+4) 5 + 0xffffffffffffffc8 = _; rw [g,bp,(waitLocal sp).2.1])
    (opt.move st.frame).writable.toBacked
  have u6 := waitNot o u5.dest
  have u7 := waitBit o u6.dest
  have u8 := waitShift o u7.dest
  have u9 := jump8 o u8.dest 7 b201d3c (by decide)
  have di : reg (stage r (k+5)) 7 = options := u5.val.trans (opt.move st.frame).value
  have out : R r (k+9) 7 = waitPending options := by
    unfold R
    rw [u9.regs,u8.val]; unfold R
    rw [u7.val]; unfold lo
    rw [u6.val]; unfold lo
    rw [di]; simpa using waitPending_eq options
  exact ⟨_,u9.dest,((((st.trans u5.still).trans u6.still).trans u7.still).trans u8.still).trans u9.still,
    (u9.regs 4).trans ((u8.other 4 (by decide)).trans ((u7.other 4 (by decide)).trans
      ((u6.other 4 (by decide)).trans ((u5.other 4 (by decide)).trans (g 4))))),.inr ⟨seen.mp z,out⟩⟩

private theorem waitReap (o : Ordinary r) (h : Reached r k root 0x201cea)
    (bx : R r k 3 = field s 688) (live : LiveTables (M r k)) :
    Reached r (k+3) root 0x201cfb ∧ Flow r k (k+3) (Header s) ∧
    (∀ z, z ≠ 7 → R r (k+3) z = R r k z) ∧ Freed (M r (k+3)) s ∧
    R r (k+3) 7 = (D r k (field s 692) 32).setWidth 64 := by
  have := fieldNat s (j := 688) (by decide)
  have := fieldNat s (j := 692) (by decide)
  have := fieldNat s (j := 696) (by decide)
  have u := load32LowStep o h 7 (.base 3 (.d8 4)) (by decide) rfl rfl b201cea
    (a := field s 692) (by
      change R r k 3 + 4 = _; rw [bx]
      exact (by decide : ∀ i : Slot, field i 688 + 4 = field i 692) s)
    (live.backed (by omega) (by omega))
  have bx' := (u.other 3 (by decide)).trans bx
  have lv := live.flow (P := Headers) (.plain u.still)
  have v := put64 o u.dest (.base 3 .none) (by decide) rfl rfl 0 b201ced (a := field s 688)
    (by change reg (stage r (k+1)) 3 + 0#64 = _; rw [bx',BitVec.add_zero]) lv (by omega) (by omega)
  have w := put32 o v.dest (.base 3 (.d8 8)) (by decide) rfl rfl 0 b201cf4 (a := field s 696)
    (by change R r (k+2) 3 + 8 = _; rw [v.regs]; unfold R; rw [bx']
        exact (by decide : ∀ i : Slot, field i 688 + 8 = field i 696) s)
    (lv.flow v.flow) (by omega) (by omega)
  exact ⟨w.dest,((Flow.plain u.still).trans (v.flow.allow (headerMask (by decide) (by decide)))).trans
    (w.flow.allow (headerMask (by decide) (by decide))),fun j n =>
      (w.regs j).trans ((v.regs j).trans (u.other j n)),freedAfter v.value w.flow w.value,
    (w.regs 7).trans ((v.regs 7).trans (u.val.trans (num_word_eq_memLoad32 _ _)))⟩

private theorem waitFoundEnd (o : Ordinary r) (h : Reached r k root 0x201cfb)
    (flag : (R r k 14).setWidth 8 = 0) :
    Reached r (k+6) root 0x201d45 ∧ Still r k (k+6) ∧
    (∀ z, z ≠ 0 → R r (k+6) z = R r k z) := by
  have u1 := xor32SelfStep o h 0xc0 rfl rfl b201cfb
  have u2 := nop3Step o u1.dest b201cfd
  obtain ⟨u3,f3⟩ := test8SelfStep o u2.dest 0xc0 rfl (by decide) (by decide) rfl b201d00
  have yes : cc (stage r (k+3)) 4 = true := by
    rw [f3]; change decide ((reg (stage r (k+2)) 0).setWidth 8 = 0) = _
    erw [u2.regs,u1.val]; rfl
  have u4 := cond8 o u3.dest 4 0x20 true yes b201d02 (by decide)
  obtain ⟨u5,f5⟩ := waitFlag o u4.dest
  have yes' : cc (stage r (k+5)) 4 = true := by
    unfold R at f5 flag; rw [f5,u4.regs,u3.regs,u2.regs,u1.other 14 (by decide),flag]; rfl
  have u6 := cond8 o u5.dest 4 0x1b true yes' b201d28 (by decide)
  refine ⟨u6.dest,(((((u1.still.trans u2.still).trans u3.still).trans u4.still).trans u5.still).trans u6.still),?_⟩
  intro z nz; unfold R
  rw [u6.regs,u5.regs,u4.regs,u3.regs,u2.regs,u1.other z nz]

private theorem localWritable {m : Ram} (room : Space m (sysFrame sp) 17) :
    Writable m (statusAddr (sysFrame sp)) 4 := by
  obtain ⟨a,b,_,_,_,lo,hi⟩ := waitBounds room
  refine ⟨⟨by omega,by unfold ceiling; omega,?_⟩,?_⟩
  · intro j hj
    unfold statusAddr
    rw [BitVec.add_assoc,show (4 : Word) = BitVec.ofNat 64 4 from rfl,←BitVec.ofNat_add]
    exact room.fst.live _ (by omega)
  intro j hj hit
  have bd : 0x1600000 ≤ c6iMetalLayout.pageTables.base.toNat := by decide
  have low := Nat.le_trans bd hit.1
  rw [small_add (by omega)] at low; omega

private theorem waitCopyEnter {pid : BitVec 32} (o : Ordinary r)
    (h : Reached r k root 0x201cae) (args : WaitRegs r k sp buf slot pid)
    (bx : R r k 3 = field s 688) (room : Space (M r k) (sysFrame sp) 17)
    (live : LiveTables (M r k)) :
    AtCall r (k+8) root 0x205b90 0x201ccc (waitSp (sysFrame sp)-8) (proc slot) buf
      (statusAddr (sysFrame sp)) 4 ∧
    Flow r k (k+8) (StackPart (sysFrame sp)) ∧
    D r (k+8) (statusAddr (sysFrame sp)) 32 = D r k (field s 720) 32 ∧
    PreservesCallee r k (k+7) ∧
    (∀ z, z ≠ 4 → R r (k+8) z = R r (k+7) z) := by
  have addr := fieldNat s (j := 720) (by decide)
  obtain ⟨a,b,_,_,e,lo,hi⟩ := waitBounds room
  have u1 := load32LowStep o h 0 (.base 3 (.d8 32)) (by decide) rfl rfl b201cae
    (a := field s 720) (by
      change R r k 3 + 32 = _; rw [bx]
      exact (by decide : ∀ t : Slot, field t 688 + 32 = field t 720) s)
    (live.backed (by omega) (by omega))
  have st : Flow r k (k+1) (StackPart (sysFrame sp)) := .plain u1.still
  obtain ⟨d2,after,_,_,g2,f2⟩ := local32 o u1.dest 0 (.base 5 (.d8 0xd4)) (by decide) rfl rfl b201cb1
    (dst := statusAddr (sysFrame sp)) (by
      have bp := (u1.other 5 (by decide)).trans args.bp
      change reg (stage r (k+1)) 5 + 0xffffffffffffffd4 = _
      rw [bp,(waitLocal sp).2.2.2.2])
    (localWritable (flowSpace st room)) (by omega)
  have value : D r (k+2) (statusAddr (sysFrame sp)) 32 = D r k (field s 720) 32 :=
    (memLoad_after_store_self after (by omega) (by decide) (by decide)).trans
      (readLo (show R r (k+1) 0 = _ from u1.val))
  have f := st.trans (f2.allow (by intro x hx; unfold RangeMask at hx; unfold StackPart; omega))
  have u3 := mov32Imm32Step o d2 0xb9 (by unfold MovImmOpcode; decide) 4 b201cb4
  have u4 := storeLocal o u3.dest 7 0xb8 b201cb9 (a := callerAddr (sysFrame sp)) (by
    have bp : R r (k+3) 5 = sp-8 := (u3.other 5 (by decide)).trans
      ((g2 5).trans ((u1.other 5 (by decide)).trans args.bp))
    rw [bp]; exact (waitLocal sp).2.2.2.1)
    ((f.trans (.plain u3.still)).cell room.rest.rest.rest.fst)
  have u5 := mov64RRStep o u4.dest 0x4c 0xe7 (by decide) rfl b201cbd
  have u6 := mov64RRStep o u5.dest 0x4c 0xfe (by decide) rfl b201cc0
  have u7 := lea64Step o u6.dest 0x48 (by decide) 2 (.base 5 (.d8 0xd4)) (by decide) rfl rfl b201cc3
  have g4 : ∀ z, z ≠ 0 → z ≠ 1 → R r (k+4) z = R r k z := fun z n0 n1 =>
    (u4.regs z).trans ((u3.other z n1).trans ((g2 z).trans (u1.other z n0)))
  have g7 : PreservesCallee r k (k+7) := by
    intro z c; obtain ⟨n0,n1,n2,n6,n7,_⟩ := calleeFree c
    exact (u7.other z n2).trans ((u6.other z n6).trans ((u5.other z n7).trans (g4 z n0 n1)))
  have pos := (g7 4 (by unfold callee; decide)).trans args.rsp
  have t := (u5.still.trans u6.still).trans u7.still
  have f7 := ((Flow.plain u3.still).trans u4.flow).trans (.plain t)
  have val7 := (flowMemLoadEq f7 (statusAddr (sysFrame sp)) 32 (by omega) (by
    intro i lt
    change ¬ RangeMask (callerAddr (sysFrame sp)) 8 (statusAddr (sysFrame sp) + BitVec.ofNat 64 i)
    unfold RangeMask; rw [small_add (by omega)]; omega)).trans value
  have f07 := f.trans (f7.allow (by
    intro x hx
    change RangeMask (callerAddr (sysFrame sp)) 8 x at hx
    unfold RangeMask at hx; unfold StackPart; omega))
  have room' := waitSpace (flowSpace f07 room)
  have call1 := call o u7.dest (by unfold R at pos; rw [pos]) room'.fst 0x3ec4 b201cc7 (by decide)
  have f8 := Flow.push call1 (sub8Bound room'.fst)
  have arg7 := (call1.regs 7 (by decide)).trans ((u7.other 7 (by decide)).trans
    ((u6.other 7 (by decide)).trans (u5.val.trans ((g4 12 (by decide) (by decide)).trans args.caller))))
  have arg6 := (call1.regs 6 (by decide)).trans ((u7.other 6 (by decide)).trans
    (u6.val.trans ((u5.other 15 (by decide)).trans ((g4 15 (by decide) (by decide)).trans args.buffer))))
  have arg2 : R r (k+8) 2 = statusAddr (sysFrame sp) := by
    apply (call1.regs 2 (by decide)).trans; apply u7.val.trans
    have bp := (u6.other 5 (by decide)).trans ((u5.other 5 (by decide)).trans
      ((g4 5 (by decide) (by decide)).trans args.bp))
    change reg (stage r (k+6)) 5 + 0xffffffffffffffd4 = _
    rw [bp,(waitLocal sp).2.2.2.2]
  have arg1 := (call1.regs 1 (by decide)).trans ((u7.other 1 (by decide)).trans
    ((u6.other 1 (by decide)).trans ((u5.other 1 (by decide)).trans ((u4.regs 1).trans u3.val))))
  exact ⟨⟨call1.dest,call1.ptr,call1.keep room'.fst,call1.top,arg7,arg6,arg2,arg1⟩,
    f07.trans (f8.allow (by intro x hx; unfold StackPart at *; omega)),
    (flowMemLoadEq f8 _ _ (by omega) (by intro i lt; unfold StackPart; rw [small_add (by omega)]; omega)).trans val7,
    g7,call1.regs⟩

private theorem waitCopyReturn (o : Ordinary r) (h : Reached r k root 0x201ccc)
    (bp : R r k 5 = sp-8) (room : Space (M r k) (sysFrame sp) 17) :
    Still r k (k+7) ∧ PreservesCallee r k (k+7) ∧
    ((R r k 0 = 0 ∧ Reached r (k+7) root 0x201cea) ∨
      (R r k 0 ≠ 0 ∧ Reached r (k+7) root 0x201cfb ∧ R r (k+7) 7 = 0xfffffffffffffff2)) := by
  have u1 := waitYes2 o h
  have u2 := Dispatch.load64Step o u1.dest 0x48 (by decide) 7 (.base 5 (.d8 0xb8)) (by decide)
    rfl rfl b201cd2 (a := callerAddr (sysFrame sp)) (by
      change reg (stage r (k+1)) 5 + 0xffffffffffffffb8 = _
      unfold R at bp; rw [u1.other 5 (by decide),bp,(waitLocal sp).2.2.2.1])
    (room.rest.rest.rest.fst.transport u1.below).writable.toBacked
  have u3 := Dispatch.load64Step o u2.dest 0x48 (by decide) 6 (.base 5 (.d8 0xc0)) (by decide)
    rfl rfl b201cd6 (a := pidAddr (sysFrame sp)) (by
      change reg (stage r (k+2)) 5 + 0xffffffffffffffc0 = _
      unfold R at bp; rw [u2.other 5 (by decide),u1.other 5 (by decide),bp,(waitLocal sp).2.2.1])
    (room.rest.rest.fst.transport (u1.still.trans u2.still).frame).writable.toBacked
  obtain ⟨u4,f4,_⟩ := test64SelfStep o u3.dest 0x48 0xc0 (by decide) rfl rfl b201cda
  obtain ⟨u5,f5⟩ := waitError o u4.dest
  obtain ⟨u6,f6⟩ := waitSelect o u5.dest
  have cond : cc (stage r (k+5)) 5 = decide (R r k 0 ≠ 0) := by
    rw [cc,f5,condHolds_5,←condHolds_4,←cc,f4]
    change (!decide (reg (stage r (k+3)) 0 = 0)) = _
    rw [u3.other 0 (by decide),u2.other 0 (by decide),u1.other 0 (by decide)]
    simp [R]
  have cond' : cc (stage r (k+6)) 5 = decide (R r k 0 ≠ 0) := by rw [cc,f6]; exact cond
  have u7 := cond8 o u6.dest 5 0x11 _ cond' b201ce8 (by decide)
  refine ⟨((((((u1.still.trans u2.still).trans u3.still).trans u4.still).trans u5.still).trans u6.still).trans u7.still),?_,?_⟩
  · intro z c
    obtain ⟨n0,_,_,n6,n7,_,n9,_⟩ := calleeFree c
    unfold R; rw [u7.regs z, u6.other z n7, u5.other z n0, u4.regs z, u3.other z n6, u2.other z n7, u1.other z n9]
  · have d := u7.dest
    by_cases ok : R r k 0 = 0
    · rw [decide_eq_false (Not.intro fun ne => ne ok)] at d; exact .inl ⟨ok,d⟩
    rw [decide_eq_true ok] at d
    refine .inr ⟨ok,d,(u7.regs 7).trans (u6.val.trans ?_)⟩
    rw [cond,decide_eq_true ok]; exact u5.val

def Reported (r : KernelRun) (k l : Nat) (sp buf : Word) (slot s : Slot) :=
  ∃ a b, k ≤ a ∧ a ≤ b ∧ b ≤ l ∧
    D r a (statusAddr (sysFrame sp)) 32 = D r k (field s 720) 32 ∧
    (∀ i < 4, (M r b)[userByte slot buf i]? = (M r a)[statusAddr (sysFrame sp) + num i]?) ∧
    Flow r b l (Header s)

def Rejected (r : KernelRun) (k l : Nat) (sp buf : Word) (slot : Slot) :=
  (∃ a, k ≤ a ∧ a ≤ l ∧ InvalidUserSpan (M r a) slot buf 4 true) ∧
    Flow r k l (StackPart (sysFrame sp))

private theorem waitStatus {pid : BitVec 32} (o : Ordinary r)
    (h : Reached r k root 0x201cae) (args : WaitRegs r k sp buf slot pid)
    (bx : R r k 3 = field s 688) (room : Space (M r k) (sysFrame sp) 17)
    (live : LiveTables (M r k)) (mem : WaitMemory r k root slot buf) :
    ∃ l, Flow r k l (WaitCopyWrites (sysFrame sp)) ∧ PreservesCallee r k l ∧
      ((Reached r l root 0x201cea ∧ Reported r k l sp buf slot s) ∨
        (Reached r l root 0x201cfb ∧ R r l 7 = 0xfffffffffffffff2 ∧ Rejected r k l sp buf slot)) := by
  obtain ⟨a,front,status,g,g'⟩ := waitCopyEnter o h args bx room live
  obtain ⟨a1,a2,_,_,_,lo,hi⟩ := waitBounds room
  have sub := sub8Bound (waitSpace room).fst
  have space := flowSpace front room
  obtain ⟨j,back,f,res⟩ := copyWaitStatus o a (by decide) (waitSpace space).rest
    (localWritable space) (by omega) (by omega) (mem.stack front hi)
  have keep : PreservesCallee r k j := by
    intro z c
    by_cases nz : z = 4
    · subst z; exact back.ptr.trans ((BitVec.sub_add_cancel _ _).trans args.rsp.symm)
    exact (back.keep z c nz).trans ((g' z nz).trans (g z c))
  obtain ⟨tail,keep',out⟩ := waitCopyReturn o back.dest
    ((keep 5 (by unfold callee; decide)).trans args.bp) (flowSpace f space)
  have grow : ∀ x, StackPart (waitSp (sysFrame sp)-8) x → StackPart (sysFrame sp) x :=
    fun x t => ⟨t.1,by have := t.2; omega⟩
  have fl := (front.allow (Q := WaitCopyWrites (sysFrame sp)) (fun _ => Or.inl)).trans
    (f.allow fun x => Or.imp_left (grow x))
  refine ⟨j+7,fl.trans (.plain tail),keep.trans keep',?_⟩
  rcases res with ⟨err,bad,stack⟩ | ⟨ok,copied⟩
  · rcases out with ⟨z,_⟩|⟨_,d,v⟩
    · rw [err] at z; contradiction
    exact .inr ⟨d,v,⟨⟨k+8,by omega,Nat.le_trans f.order tail.order,bad⟩,
      (front.trans (by unfold R at stack; rw [a.ptr] at stack; exact stack.allow grow)).trans (.plain tail)⟩⟩
  rcases out with ⟨_,d⟩|⟨nz,_⟩
  · exact .inl ⟨d,⟨k+8,j,by omega,f.order,tail.order,status,copied,.plain tail⟩⟩
  exact False.elim (nz ok)

def WaitWrites (base : Word) (x : Word) := WaitCopyWrites base x ∨ Headers x

def WaitReaped (r : KernelRun) (k l : Nat) (sp buf : Word) (slot s : Slot) :=
  Freed (M r l) s ∧ R r l 7 = (D r k (field s 692) 32).setWidth 64 ∧
  ((buf = 0 ∧ Flow r k l (Header s)) ∨ (buf ≠ 0 ∧ Reported r k l sp buf slot s))

theorem Reported.after (e : Reported r k l sp buf slot s) (f : Flow r l u (Header s)) :
    Reported r k u sp buf slot s := by
  obtain ⟨a,b,ka,ab,bl,eq,bytes,last⟩ := e
  exact ⟨a,b,ka,ab,Nat.le_trans bl f.order,eq,bytes,last.trans f⟩

theorem Reported.before (e : Reported r l u sp buf slot s) (f : Still r k l) :
    Reported r k u sp buf slot s := by
  obtain ⟨a,b,la,ab,bu,eq,bytes,last⟩ := e
  exact ⟨a,b,Nat.le_trans f.order la,ab,bu,eq.trans (stillField f s (by decide) (by decide)),bytes,last⟩

theorem Rejected.before (e : Rejected r l u sp buf slot) (f : Still r k l) :
    Rejected r k u sp buf slot := by
  obtain ⟨⟨a,la,au,bad⟩,fl⟩ := e
  exact ⟨⟨a,Nat.le_trans f.order la,au,bad⟩,(Flow.plain f).trans fl⟩

theorem WaitReaped.before (e : WaitReaped r l u sp buf slot s) (f : Still r k l) :
    WaitReaped r k u sp buf slot s := by
  refine ⟨e.1,e.2.1.trans (congrArg (BitVec.setWidth 64) (stillField f s (by decide) (by decide))),?_⟩
  exact e.2.2.imp (fun v => ⟨v.1,(Flow.plain f).trans v.2⟩) (fun v => ⟨v.1,v.2.before f⟩)

theorem Freed.still (e : Freed (M r k) s) (st : Still r k l) : Freed (M r l) s :=
  ⟨(stillField st s (by decide) (by decide)).trans e.1,
   (stillField st s (by decide) (by decide)).trans e.2⟩

private theorem waitZombiePath {pid : BitVec 32} (o : Ordinary r)
    (h : Reached r k root 0x201ca9) (args : WaitRegs r k sp buf slot pid)
    (bx : R r k 3 = field s 688) (flag : (R r k 14).setWidth 8 = 0)
    (room : Space (M r k) (sysFrame sp) 17) (live : LiveTables (M r k))
    (mem : buf ≠ 0 → WaitMemory r k root slot buf) :
    ∃ l, Reached r l root 0x201d45 ∧ R r l 4 = waitSp (sysFrame sp) ∧
      Flow r k l (WaitWrites (sysFrame sp)) ∧
      (WaitReaped r k l sp buf slot s ∨
       (buf ≠ 0 ∧ R r l 7 = 0xfffffffffffffff2 ∧ Rejected r k l sp buf slot)) := by
  obtain ⟨v,f,_⟩ := test64SelfStep o h 0x4d 0xff (by decide) rfl rfl b201ca9
  have cond : cc (stage r (k+1)) 4 = decide (buf = 0) := by rw [←args.buffer]; exact f
  have b := cond8 o v.dest 4 0x3c _ cond b201cac (by decide)
  have d := b.dest
  have st := v.still.trans b.still
  have g : ∀ z, R r (k+2) z = R r k z := fun z => (b.regs z).trans (v.regs z)
  have start : Flow r k (k+2) (StackPart (sysFrame sp)) := .plain st
  have fork : ∃ j, Flow r k j (WaitCopyWrites (sysFrame sp)) ∧ PreservesCallee r k j ∧
      ((Reached r j root 0x201cea ∧ ((buf = 0 ∧ Still r k j) ∨ (buf ≠ 0 ∧ Reported r k j sp buf slot s))) ∨
       (Reached r j root 0x201cfb ∧ buf ≠ 0 ∧ R r j 7 = 0xfffffffffffffff2 ∧ Rejected r k j sp buf slot)) := by
    by_cases eq : buf = 0
    · rw [decide_eq_true eq] at d
      exact ⟨_,.plain st,fun z _ => g z,.inl ⟨d,.inl ⟨eq,st⟩⟩⟩
    rw [decide_eq_false eq] at d
    have args' : WaitRegs r (k+2) sp buf slot pid :=
      ⟨(g 4).trans args.rsp,(g 5).trans args.bp,(g 12).trans args.caller,(g 15).trans args.buffer,
        (congrArg (BitVec.setWidth 32) (g 6)).trans args.arg⟩
    obtain ⟨j,w,keep,hj⟩ := waitStatus o d args' ((g 3).trans bx) (flowSpace start room)
      (live.flow start) ((mem eq).stack start (waitBounds room).2.2.2.2.2.2)
    refine ⟨j,(Flow.plain st).trans w,fun z c => (keep z c).trans (g z),?_⟩
    exact hj.imp (fun a => ⟨a.1,.inr ⟨eq,a.2.before st⟩⟩)
      (fun a => ⟨a.1,eq,a.2.1,a.2.2.before st⟩)
  obtain ⟨j,fl,keep,path⟩ := fork
  have ptr := (keep 4 (by unfold callee; decide)).trans args.rsp
  have mark := (congrArg (BitVec.setWidth 8) (keep 14 (by unfold callee; decide))).trans flag
  rcases path with ⟨dj,delivered⟩|⟨dj,nz,err,bad⟩
  · obtain ⟨endpc,freed,regs,free,pidVal⟩ := waitReap o dj
      ((keep 3 (by unfold callee; decide)).trans bx) (live.flow fl)
    obtain ⟨dest,tail,gl⟩ := waitFoundEnd o endpc
      ((congrArg (BitVec.setWidth 8) (regs 14 (by decide))).trans mark)
    have := fieldNat s (j := 692) (by decide)
    have old : D r j (field s 692) 32 = D r k (field s 692) 32 := by
      apply flowMemLoadEq fl _ _ (by omega)
      intro i hi; unfold WaitCopyWrites StackPart; rw [small_add (by omega)]; omega
    have last := freed.trans (.plain tail)
    refine ⟨_,dest,(gl 4 (by decide)).trans ((regs 4 (by decide)).trans ptr),
      (fl.allow fun _ => Or.inl).trans (last.allow fun _ w => .inr ⟨s,w⟩),
      .inl ⟨free.still tail,(gl 7 (by decide)).trans
        (pidVal.trans (congrArg (BitVec.setWidth 64) old)),?_⟩⟩
    exact delivered.imp (fun a => ⟨a.1,(Flow.plain a.2).trans last⟩) (fun a => ⟨a.1,a.2.after last⟩)
  · obtain ⟨dest,tail,gl⟩ := waitFoundEnd o dj mark
    obtain ⟨⟨a,ka,aj,invalid⟩,noReap⟩ := bad
    exact ⟨_,dest,(gl 4 (by decide)).trans ptr,(fl.allow fun _ => Or.inl).trans (.plain tail),
      .inr ⟨nz,(gl 7 (by decide)).trans err,⟨⟨a,ka,Nat.le_trans aj tail.order,invalid⟩,
        noReap.trans (.plain tail)⟩⟩⟩

private structure WaitEntry (r : KernelRun) (k l : Nat) (root sp ret : Word) (slot : Slot) : Prop where
  dest : Reached r l root 0x201c80
  flow : Flow r k l (StackPart sp)
  saved : Words (M r l) (sysFrame sp) (sysWords r k ret)
  args : WaitRegs r l sp (R r k 2) slot (lo (stage r k) 6)
  opt : Contains (M r l) (optionAddr (sysFrame sp)) (R r k 1)
  index : R r l 13 = 0
  base : R r l 3 = waitOff 0
  flag : R r l 14 = 0
  seen : R r l 9 = 0

private theorem waitEnter (o : Ordinary r) (h : Reached r k root 0x201c50)
    (ptr : R r k 4 = sp) (top : Contains (M r k) sp ret) (room : Space (M r k) sp 23)
    (di : R r k 7 = proc slot) : WaitEntry r k (k+17) root sp ret slot := by
  unfold R at ptr
  have stk0 : Stack r k 23 [ret] := Stack.start (by rw [ptr]; exact room) (by rw [ptr]; exact top)
  have le0 : (reg (stage r k) 4).toNat ≤ sp.toNat := Nat.le_of_eq (congrArg BitVec.toNat ptr)
  have p0 := push o h rfl stk0.free.fst 0x55 (by unfold PushOpcode; decide) b201c50
  have stk1 := stk0.push p0
  have le1 : (reg (stage r (k+1)) 4).toNat ≤ sp.toNat := by rw [p0.ptr]; exact sub8_le stk0.free.fst le0
  have p1 := mov64RRStep o p0.dest 0x48 0xe5 (by decide) rfl b201c51
  have stk2 := stk1.still p1.still (p1.other 4 (by decide))
  have le2 : (reg (stage r (k+2)) 4).toNat ≤ sp.toNat := by rw [p1.other 4 (by decide)]; exact le1
  have p2 := pushHi o p1.dest rfl stk2.free.fst 0x57 (by unfold PushOpcode; decide) b201c54
  have stk3 := stk2.push p2
  have le3 : (reg (stage r (k+3)) 4).toNat ≤ sp.toNat := by rw [p2.ptr]; exact sub8_le stk2.free.fst le2
  have p3 := pushHi o p2.dest rfl stk3.free.fst 0x56 (by unfold PushOpcode; decide) b201c56
  have stk4 := stk3.push p3
  have le4 : (reg (stage r (k+4)) 4).toNat ≤ sp.toNat := by rw [p3.ptr]; exact sub8_le stk3.free.fst le3
  have p4 := pushHi o p3.dest rfl stk4.free.fst 0x55 (by unfold PushOpcode; decide) b201c58
  have stk5 := stk4.push p4
  have le5 : (reg (stage r (k+5)) 4).toNat ≤ sp.toNat := by rw [p4.ptr]; exact sub8_le stk4.free.fst le4
  have p5 := pushHi o p4.dest rfl stk5.free.fst 0x54 (by unfold PushOpcode; decide) b201c5a
  have stk6 := stk5.push p5
  have le6 : (reg (stage r (k+6)) 4).toNat ≤ sp.toNat := by rw [p5.ptr]; exact sub8_le stk5.free.fst le5
  have p6 := push o p5.dest rfl stk6.free.fst 0x53 (by unfold PushOpcode; decide) b201c5c
  have stk7 := stk6.push p6
  have fl : Flow r k (k+7) (StackPart sp) := (((((((pushFlow p0 le0).trans (.plain p1.still)).trans (pushFlow p2 le2)).trans (pushFlow p3 le3)).trans (pushFlow p4 le4)).trans (pushFlow p5 le5)).trans (pushFlow p6 le6))
  have pos : reg (stage r (k+7)) 4 = sp-8-8-8-8-8-8 := by rw [p6.ptr, p5.ptr, p4.ptr, p3.ptr, p2.ptr, p1.other 4 (by decide), p0.ptr,ptr]
  have sv15 : reg (stage r (k+2)) 15 = reg (stage r k) 15 := by rw [p1.other 15 (by decide), p0.regs 15 (by decide)]
  have sv14 : reg (stage r (k+3)) 14 = reg (stage r k) 14 := by rw [p2.regs 14 (by decide), p1.other 14 (by decide), p0.regs 14 (by decide)]
  have sv13 : reg (stage r (k+4)) 13 = reg (stage r k) 13 := by rw [p3.regs 13 (by decide), p2.regs 13 (by decide), p1.other 13 (by decide), p0.regs 13 (by decide)]
  have sv12 : reg (stage r (k+5)) 12 = reg (stage r k) 12 := by rw [p4.regs 12 (by decide), p3.regs 12 (by decide), p2.regs 12 (by decide), p1.other 12 (by decide), p0.regs 12 (by decide)]
  have sv3 : reg (stage r (k+6)) 3 = reg (stage r k) 3 := by rw [p5.regs 3 (by decide), p4.regs 3 (by decide), p3.regs 3 (by decide), p2.regs 3 (by decide), p1.other 3 (by decide), p0.regs 3 (by decide)]
  have saved := stk7.words
  rw [pos] at saved
  change Words (M r (k+7)) (sp-8-8-8-8-8-8) [reg (stage r (k+6)) 3,reg (stage r (k+5)) 12,reg (stage r (k+4)) 13,reg (stage r (k+3)) 14,reg (stage r (k+2)) 15,reg (stage r k) 5,ret] at saved
  rw [sv3,sv12,sv13,sv14,sv15] at saved
  have arg1 : reg (stage r (k+7)) 1 = reg (stage r k) 1 := by rw [p6.regs 1 (by decide), p5.regs 1 (by decide), p4.regs 1 (by decide), p3.regs 1 (by decide), p2.regs 1 (by decide), p1.other 1 (by decide), p0.regs 1 (by decide)]
  have arg2 : reg (stage r (k+7)) 2 = reg (stage r k) 2 := by rw [p6.regs 2 (by decide), p5.regs 2 (by decide), p4.regs 2 (by decide), p3.regs 2 (by decide), p2.regs 2 (by decide), p1.other 2 (by decide), p0.regs 2 (by decide)]
  have arg6 : reg (stage r (k+7)) 6 = reg (stage r k) 6 := by rw [p6.regs 6 (by decide), p5.regs 6 (by decide), p4.regs 6 (by decide), p3.regs 6 (by decide), p2.regs 6 (by decide), p1.other 6 (by decide), p0.regs 6 (by decide)]
  have arg7 : reg (stage r (k+7)) 7 = reg (stage r k) 7 := by rw [p6.regs 7 (by decide), p5.regs 7 (by decide), p4.regs 7 (by decide), p3.regs 7 (by decide), p2.regs 7 (by decide), p1.other 7 (by decide), p0.regs 7 (by decide)]
  have bp : reg (stage r (k+7)) 5 = sp-8 := by
    rw [p6.regs 5 (by decide),p5.regs 5 (by decide),p4.regs 5 (by decide),p3.regs 5 (by decide),
      p2.regs 5 (by decide)]
    exact p1.val.trans (p0.ptr.trans (congrArg (·-8) ptr))
  have locals : Space (M r (k+7)) (sysFrame sp) 17 :=
    flowSpace fl room.rest.rest.rest.rest.rest.rest
  obtain ⟨ba,bs,bo,bp',bc,lowBound,hi⟩ := waitBounds locals
  have le : (sysFrame sp).toNat ≤ sp.toNat :=
    sub8_le room.rest.rest.rest.rest.rest.fst (sub8_le room.rest.rest.rest.rest.fst
      (sub8_le room.rest.rest.rest.fst (sub8_le room.rest.rest.fst (sub8_le room.rest.fst
        (sub8_le room.fst (Nat.le_refl _))))))
  have u1 := waitAlloc o p6.dest
  have u2 := storeLocal o u1.dest 1 0xc8 b201c61 (a := optionAddr (sysFrame sp)) (by
    have eq := (u1.other 5 (by decide)).trans bp
    unfold R; rw [eq]; exact (waitLocal sp).2.1)
    (locals.rest.fst.transport u1.below)
  have g2 : ∀ z, reg (stage r (k+9)) z = reg (stage r (k+8)) z := u2.regs
  have u3 := mov64RRStep o u2.dest 0x49 0xd7 (by decide) rfl b201c65
  have u4 := mov64RRStep o u3.dest 0x49 0xfc (by decide) rfl b201c68
  have u5 := xor32SelfRexStep o u4.dest 0x45 0xed (by decide) rfl rfl b201c6b
  have u6 := mov32Imm32Step o u5.dest 0xbb (by unfold MovImmOpcode; decide) 0x20d4c0 b201c6e
  have u7 := xor32SelfRexStep o u6.dest 0x45 0xf6 (by decide) rfl rfl b201c73
  have u8 := xor32SelfRexStep o u7.dest 0x45 0xc9 (by decide) rfl rfl b201c76
  have st := (((((u3.still.trans u4.still).trans u5.still).trans u6.still).trans u7.still).trans u8.still)
  have f8 := ((Flow.plain u1.still).trans u2.flow).trans (.plain st)
  have bp8 : reg (stage r (k+15)) 5 = sp-8 := by
    rw [u8.other 5 (by decide), u7.other 5 (by decide), u6.other 5 (by decide), u5.other 5 (by decide), u4.other 5 (by decide), u3.other 5 (by decide), g2 5, u1.other 5 (by decide),bp]
  have u9 := storeLocal o u8.dest 6 0xc0 b201c79 (a := pidAddr (sysFrame sp)) (by
    unfold R; rw [bp8]; exact (waitLocal sp).2.2.1) (f8.cell locals.rest.rest.fst)
  have g9 : ∀ z, reg (stage r (k+16)) z = reg (stage r (k+15)) z := u9.regs
  have u10 := nop3Step o u9.dest b201c7d
  have post := u9.flow.trans (.plain u10.still)
  have localFlow : Flow r (k+7) (k+17) (StackPart (sysFrame sp)) := (f8.join post).allow (by
    intro x w
    change RangeMask (optionAddr (sysFrame sp)) 8 x ∨ RangeMask (pidAddr (sysFrame sp)) 8 x at w
    unfold RangeMask at w; unfold StackPart; omega)
  have total := fl.trans (localFlow.allow fun _ t => ⟨t.1,Nat.lt_of_lt_of_le t.2 le⟩)
  have optVal : D r (k+9) (optionAddr (sysFrame sp)) 64 = R r k 1 :=
    u2.value.trans ((u1.other 1 (by decide)).trans arg1)
  have opt : Contains (M r (k+17)) (optionAddr (sysFrame sp)) (R r k 1) := by
    refine ⟨localFlow.cell locals.rest.fst,
      (flowMemLoadEq post _ _ (by omega) ?_).trans ((stillMemLoadEq st _ _ (by omega)).trans optVal)⟩
    intro i lt
    change ¬RangeMask (pidAddr (sysFrame sp)) 8 (optionAddr (sysFrame sp)+BitVec.ofNat 64 i)
    unfold RangeMask; rw [small_add (by omega)]; omega
  have w : Words (M r (k+7)) (sysFrame sp) (sysWords r k ret) := saved
  refine ⟨u10.dest,total,(ProcFlow.ofFlow localFlow).saved w (by
    intro x ge _ t; exact Nat.not_lt_of_ge ge t.2),⟨?_,?_,?_,?_,?_⟩,opt,?_,?_,?_,?_⟩
  · unfold R; rw [u10.regs 4, g9 4, u8.other 4 (by decide), u7.other 4 (by decide), u6.other 4 (by decide), u5.other 4 (by decide), u4.other 4 (by decide), u3.other 4 (by decide), g2 4,u1.val]; unfold R; rw [pos]; rfl
  · unfold R; rw [u10.regs,g9,bp8]
  · have v : reg (stage r (k+11)) 12 = reg (stage r (k+10)) 7 := u4.val
    unfold R at di ⊢; rw [u10.regs 12, g9 12, u8.other 12 (by decide), u7.other 12 (by decide), u6.other 12 (by decide), u5.other 12 (by decide),v,u3.other 7 (by decide), g2 7, u1.other 7 (by decide),arg7,di]
  · have v : reg (stage r (k+10)) 15 = reg (stage r (k+9)) 2 := u3.val
    unfold R; rw [u10.regs 15, g9 15, u8.other 15 (by decide), u7.other 15 (by decide), u6.other 15 (by decide), u5.other 15 (by decide), u4.other 15 (by decide),v,g2 2,u1.other 2 (by decide),arg2]
  · unfold lo; rw [u10.regs 6, g9 6, u8.other 6 (by decide), u7.other 6 (by decide), u6.other 6 (by decide), u5.other 6 (by decide), u4.other 6 (by decide), u3.other 6 (by decide), g2 6, u1.other 6 (by decide),arg6]
  · unfold R; rw [u10.regs 13, g9 13, u8.other 13 (by decide), u7.other 13 (by decide), u6.other 13 (by decide)]; exact u5.val
  · unfold R; rw [u10.regs 3, g9 3, u8.other 3 (by decide), u7.other 3 (by decide)]; exact u6.val
  · unfold R; rw [u10.regs 14, g9 14, u8.other 14 (by decide)]; exact u7.val
  · unfold R; rw [u10.regs 9, g9 9]; exact u8.val

private theorem waitLeave {j : Nat} (o : Ordinary r) (h : Reached r k root 0x201d48)
    (ptr : R r k 4 = waitSp (sysFrame sp)) (saved : Words (M r k) (sysFrame sp) (sysWords r j ret))
    (low : ret.toNat < 2^32) :
    Reached r (k+8) root ret ∧ R r (k+8) 4 = sp+8 ∧ R r (k+8) 0 = R r k 0 ∧
    (∀ z, callee z → z ≠ 4 → R r (k+8) z = R r j z) ∧ Still r k (k+8) := by
  unfold sysWords sysFrame at saved
  have p0 := add64Imm8Step o h 0x48 0xc4 40 (by decide) rfl rfl b201d48
  have pos0 : R r (k+1) 4 = sp-8-8-8-8-8-8 := by
    have v : R r (k+1) 4 = R r k 4 + 40 := p0.val
    rw [v,ptr]; exact BitVec.sub_add_cancel _ _
  have w0 := (saved).above (mem' := M r (k+1)) (.plain p0.still.frame)
  have p1 := pop o p0.dest pos0 w0.first 0x5b (by unfold PopOpcode; decide) (by decide) b201d4c
  have pos1 := p1.ptr.trans (BitVec.sub_add_cancel _ 8)
  have w1 := w0.rest.above (mem' := M r (k+2)) (.plain p1.still.frame)
  rw [BitVec.sub_add_cancel] at w1
  have p2 := popHi o p1.dest pos1 w1.first 0x5c (by unfold PopOpcode; decide) (by decide) b201d4d
  have pos2 := p2.ptr.trans (BitVec.sub_add_cancel _ 8)
  have w2 := w1.rest.above (mem' := M r (k+3)) (.plain p2.still.frame)
  rw [BitVec.sub_add_cancel] at w2
  have p3 := popHi o p2.dest pos2 w2.first 0x5d (by unfold PopOpcode; decide) (by decide) b201d4f
  have pos3 := p3.ptr.trans (BitVec.sub_add_cancel _ 8)
  have w3 := w2.rest.above (mem' := M r (k+4)) (.plain p3.still.frame)
  rw [BitVec.sub_add_cancel] at w3
  have p4 := popHi o p3.dest pos3 w3.first 0x5e (by unfold PopOpcode; decide) (by decide) b201d51
  have pos4 := p4.ptr.trans (BitVec.sub_add_cancel _ 8)
  have w4 := w3.rest.above (mem' := M r (k+5)) (.plain p4.still.frame)
  rw [BitVec.sub_add_cancel] at w4
  have p5 := popHi o p4.dest pos4 w4.first 0x5f (by unfold PopOpcode; decide) (by decide) b201d53
  have pos5 := p5.ptr.trans (BitVec.sub_add_cancel _ 8)
  have w5 := w4.rest.above (mem' := M r (k+6)) (.plain p5.still.frame)
  rw [BitVec.sub_add_cancel] at w5
  have p6 := pop o p5.dest pos5 w5.first 0x5d (by unfold PopOpcode; decide) (by decide) b201d55
  have pos6 := p6.ptr.trans (BitVec.sub_add_cancel _ 8)
  have w6 := w5.rest.above (mem' := M r (k+7)) (.plain p6.still.frame)
  rw [BitVec.sub_add_cancel] at w6
  have end1 := leave o p6.dest pos6 w6.first low b201d56
  refine ⟨end1.dest,end1.val,(end1.other 0 (by decide)).trans ((p6.regs 0 (by decide) (by decide)).trans ((p5.regs 0 (by decide) (by decide)).trans ((p4.regs 0 (by decide) (by decide)).trans ((p3.regs 0 (by decide) (by decide)).trans ((p2.regs 0 (by decide) (by decide)).trans ((p1.regs 0 (by decide) (by decide)).trans (p0.other 0 (by decide)))))))),?_,
    (((((((p0.still.trans p1.still).trans p2.still).trans p3.still).trans p4.still).trans p5.still).trans p6.still).trans end1.still)⟩
  intro z c ne
  rw [callee_saved_mem] at c
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (end1.other 3 (by decide)).trans ((p6.regs 3 (by decide) (by decide)).trans ((p5.regs 3 (by decide) (by decide)).trans ((p4.regs 3 (by decide) (by decide)).trans ((p3.regs 3 (by decide) (by decide)).trans ((p2.regs 3 (by decide) (by decide)).trans (p1.val))))))
  · contradiction
  · exact (end1.other 5 (by decide)).trans (p6.val)
  · exact (end1.other 12 (by decide)).trans ((p6.regs 12 (by decide) (by decide)).trans ((p5.regs 12 (by decide) (by decide)).trans ((p4.regs 12 (by decide) (by decide)).trans ((p3.regs 12 (by decide) (by decide)).trans (p2.val)))))
  · exact (end1.other 13 (by decide)).trans ((p6.regs 13 (by decide) (by decide)).trans ((p5.regs 13 (by decide) (by decide)).trans ((p4.regs 13 (by decide) (by decide)).trans (p3.val))))
  · exact (end1.other 14 (by decide)).trans ((p6.regs 14 (by decide) (by decide)).trans ((p5.regs 14 (by decide) (by decide)).trans (p4.val)))
  · exact (end1.other 15 (by decide)).trans ((p6.regs 15 (by decide) (by decide)).trans (p5.val))

def WaitOutcome (r : KernelRun) (k l : Nat) (sp : Word) (slot : Slot)
    (pid : BitVec 32) (buf options : Word) :=
  (NoZombie (M r k) slot pid 16 ∧ Still r k l ∧
    ((¬ WaitSeen (M r k) slot pid 16 ∧ R r l 7 = 0xfffffffffffffff6) ∨
     (WaitSeen (M r k) slot pid 16 ∧ R r l 7 = waitPending options))) ∨
  ∃ s, NoZombie (M r k) slot pid s.val ∧ WaitZombie (M r k) slot s pid ∧
    (WaitReaped r k l sp buf slot s ∨
      (buf ≠ 0 ∧ R r l 7 = 0xfffffffffffffff2 ∧ Rejected r k l sp buf slot))

private theorem waitBody {j : Nat} (o : Ordinary r) (e : WaitEntry r j k root sp ret slot)
    (room : Space (M r k) (sysFrame sp) 17) (live : LiveTables (M r k))
    (mem : R r j 2 ≠ 0 → WaitMemory r k root slot (R r j 2)) :
    ∃ l, Reached r l root 0x201d45 ∧ R r l 4 = waitSp (sysFrame sp) ∧
      Flow r k l (WaitWrites (sysFrame sp)) ∧
      WaitOutcome r k l sp slot (lo (stage r j) 6) (R r j 2) (R r j 1) := by
  have start : Still r k k := ⟨Nat.le_refl _,by intros; omega,by intros; omega,.refl⟩
  have mark : (R r k 14).setWidth 8 = 0 := by rw [e.flag]; rfl
  have none : lo (stage r k) 9 ≠ 0 ↔ WaitSeen (M r k) slot (lo (stage r j) 6) 0 := by
    change (R r k 9).setWidth 32 ≠ 0 ↔ _
    rw [e.seen]
    exact ⟨fun ne => False.elim (ne rfl),fun ⟨_,lt,_⟩ => by omega⟩
  obtain ⟨m,st,args,res⟩ := waitScan o live 0 (by decide) start e.args e.dest e.index e.base mark none
    (by intro t lt; omega)
  rcases res with ⟨no,d,flag,seen⟩|⟨s,prev,hit,d,bx,flag⟩
  · obtain ⟨l,hl,f,ptr,ans⟩ := waitNone o d flag seen args.bp (e.opt.move st.frame)
    exact ⟨l,hl,ptr.trans args.rsp,.plain (st.trans f),.inl ⟨no,st.trans f,ans⟩⟩
  have fl : Flow r k m (StackPart (sysFrame sp)) := .plain st
  obtain ⟨l,hl,ptr,f,ans⟩ := waitZombiePath o d args bx flag (flowSpace fl room) (live.flow fl)
    (fun nz => (mem nz).stack fl (waitBounds room).2.2.2.2.2.2)
  exact ⟨l,hl,ptr,(Flow.plain st).trans f,.inr ⟨s,prev,hit,ans.imp (fun v => v.before st)
    (fun v => ⟨v.1,v.2.1,v.2.2.before st⟩)⟩⟩

theorem waitOffStack {x : Word} (lo : 0x1200000 ≤ sp.toNat) (ge : sp.toNat ≤ x.toNat)
    (hi : x.toNat < 0x1600000) : ¬ WaitWrites sp x := by
  rintro ((v|v)|⟨s,v⟩)
  · exact Nat.not_lt_of_ge ge v.2
  · omega
  · have := fieldNat s (j := 688) (by decide)
    unfold Header RangeMask at v; omega

structure Waited (r : KernelRun) (k l : Nat) (root ret sp : Word) (slot : Slot) : Prop where
  back : SyscallResult r k l root ret sp (R r l 0) (WaitWrites sp)
  entry : Flow r k (k+17) (StackPart sp)
  result : ∃ j, WaitOutcome r (k+17) j sp slot (lo (stage r k) 6) (R r k 2) (R r k 1) ∧
    Still r j l ∧ R r l 0 = R r j 7 ∧ l = j+9

theorem sys_wait4 (o : Ordinary r) (h : Reached r k root 0x201c50)
    (ptr : R r k 4 = sp) (top : Contains (M r k) sp ret) (room : Space (M r k) sp 23)
    (low : ret.toNat < 2^32) (di : R r k 7 = proc slot) (live : LiveTables (M r k))
    (mem : R r k 2 ≠ 0 → WaitMemory r k root slot (R r k 2)) :
    ∃ l, Waited r k l root ret sp slot := by
  have v := waitEnter o h ptr top room di
  have locals : Space (M r (k+17)) (sysFrame sp) 17 :=
    flowSpace v.flow room.rest.rest.rest.rest.rest.rest
  obtain ⟨j,d,pos,fl,out⟩ := waitBody o v locals (live.flow v.flow)
    (fun nz => (mem nz).stack v.flow (by have := top.hi; omega))
  have cell : Cell (M r k) (sysFrame sp) := room.rest.rest.rest.rest.rest.fst
  have saved := (ProcFlow.ofFlow fl).saved v.saved (fun _ => waitOffStack cell.lo)
  have u := mov64RRStep o d 0x48 0xf8 (by decide) rfl b201d45
  obtain ⟨endpc,rsp,ax,g,st⟩ := waitLeave o u.dest ((u.other 4 (by decide)).trans pos)
    (saved.above (.plain u.still.frame)) low
  have tail := u.still.trans st
  have le : (sysFrame sp).toNat ≤ sp.toNat := sub8_le room.rest.rest.rest.rest.rest.fst
    (sub8_le room.rest.rest.rest.rest.fst (sub8_le room.rest.rest.rest.fst
      (sub8_le room.rest.rest.fst (sub8_le room.rest.fst (sub8_le room.fst (Nat.le_refl _))))))
  have total : Flow r k (j+9) (WaitWrites sp) :=
    ((v.flow.allow fun _ t => .inl (.inl t)).trans
      (fl.allow fun _ => Or.imp_left (Or.imp_left (fun t => ⟨t.1,Nat.lt_of_lt_of_le t.2 le⟩)))).trans
      (.plain tail)
  exact ⟨_,⟨endpc,rsp,rfl,g,total⟩,v.flow,⟨j,out,tail,ax.trans u.val,rfl⟩⟩

theorem sysWait4_preserves_confinedFds (e : Waited r k l root ret sp slot)
    (cf : ConfinedFds (M r k)) : ConfinedFds (M r l) := by
  refine (ProcFlow.ofFlow e.back.flow).confined ?_ cf
  intro s j i lt
  have := fdAddr_bounds s j
  rintro (w|w)
  · unfold WaitCopyWrites StackPart at w; rw [small_add (by omega)] at w; omega
  exact restOffFd (sp := sp) (slot := slot) s j i lt (.inr (.inr (.inr (.inl w))))

theorem sysWait4_preserves_authority (e : Waited r k l root ret sp slot) :
    PreservedAuthority (M r k) (M r l) := by
  intro s off ok
  have := fieldNat s (j := off) (by omega)
  apply flowMemLoadEq e.back.flow _ _ (by omega)
  intro i hi
  have := small_add (a := field s off) (i := i) (by omega)
  rintro (w|⟨t,w⟩)
  · unfold WaitCopyWrites StackPart at w; omega
  have := fieldNat t (j := 688) (by decide)
  unfold Header RangeMask at w
  by_cases h : s.val < t.val <;> omega

end Channel
end JobChannel.HTTPS.Agent.Low
