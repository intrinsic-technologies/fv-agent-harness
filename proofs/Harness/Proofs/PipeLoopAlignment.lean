import Harness.Proofs.PipeHeaderLoads
import X86Proofs.Instructions.NopMem.Triple
import X86Proofs.Instructions.Nop.Triple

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

theorem padSend (o : Ordinary r) (h : Reached r k root 0x202886) :
    Retained r k root 0x202890 := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have ok : ∀ q ∈ [0x66,0x2e], NopPrefix q := by simp [NopPrefix]
  have bytes : Slice 0x202886 (encodeNopM [0x66,0x2e] (.sib 0 (some 0) 0 (.d32 0))) :=
    by constructor; decide; decide; kernel_rfl
  obtain ⟨t,step,e⟩ := plain h 0x202890
    (nop_m_effect_step 0x202886 [0x66,0x2e] ok (by decide) (.sib 0 (some 0) 0 (.d32 0)) (by decide) rfl rfl)
    (nop_m_effect_exact 0x202886 [0x66,0x2e] ok (by decide) (.sib 0 (some 0) 0 (.d32 0)) (by decide) rfl rfl)
    h.pc bytes rfl rfl
  exact Fetched.keep step o (fun j => e.agrees.agree (.reg j) (by simp) rfl)

theorem padRead (o : Ordinary r) (h : Reached r k root 0x20260e) :
    Retained r k root 0x202610 := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have bytes : Slice 0x20260e [0x66,0x90] := by constructor; decide; decide; kernel_rfl
  obtain ⟨t,step,e⟩ := plain h 0x202610
    (nop_66_effect_step 0x20260e)
    (nop_66_effect_exact 0x20260e)
    h.pc bytes rfl rfl
  exact Fetched.keep step o (fun j => e.agrees.agree (.reg j) (by simp) rfl)

end JobChannel.HTTPS.Agent.Low
