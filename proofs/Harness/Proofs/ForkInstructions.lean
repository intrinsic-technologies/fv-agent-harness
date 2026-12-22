import Harness.Proofs.ForkGate
import X86Proofs.Instructions.Add.Generated.Imm32.Triple
import X86Proofs.Instructions.Sub.Generated.RR.Triple
import X86Proofs.Instructions.Cmp.Generated.RM.Triple
import X86Proofs.Instructions.Shl.Generated.R.Triple

set_option autoImplicit false
set_option maxHeartbeats 2400000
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
open _root_.JobChannel.HTTPS.Agent.Low.Dispatch (procAddr_val)
open _root_.JobChannel.HTTPS.Agent.Pipes (small_add Stationary)
variable {root ret sp : Word} {r : KernelRun} {k l : Nat} {P : Word → Prop}
variable {m m' : Ram} {slot : Fin 16}

open ForkBytes
variable {p a : Word} {dst src : Fin 16}

theorem advanceSlot (o : Ordinary r) (h : Reached r k root 0x20143c) :
    Changed r k root 0x201443 1 (reg (stage r k) 1 + 912) ∧
    flags (stage r (k+1)) = (addSpec (reg (stage r k) 1) (912 : Word)).2 := by
  letI := binding r k; letI : MemoryLayout Uart.Bus := layout; letI := fetch root; letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x201443
    (add_r64_imm32_effect_step 0x20143c 0x48 0xc1 0x390 (by decide) rfl rfl)
    (add_r64_imm32_effect_exact 0x20143c 0x48 0xc1 0x390 (by decide) rfl rfl) h.pc b20143c rfl rfl
  constructor
  · exact Fetched.change step o e.writes fun j ne =>
      e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1, .flags, .rip]; simp; exact ne) rfl
  · rw [(Fetched.result step o).next o]
    exact exactFlags e.flags

theorem bumpPage (o : Ordinary r) (h : Reached r k root 0x20bc63) :
    Changed r k root 0x20bc6a 3 (reg (stage r k) 3 + 4096) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨_,step,e⟩ := plain h 0x20bc6a
    (add_r64_imm32_effect_step 0x20bc63 0x48 0xc3 0x1000 (by decide) rfl rfl)
    (add_r64_imm32_effect_exact 0x20bc63 0x48 0xc3 0x1000 (by decide) rfl rfl) h.pc b20bc63 rfl rfl
  exact Fetched.change step o e.writes fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 3, .flags, .rip]; simp; exact ne) rfl

theorem delta20146f (o : Ordinary r) (h : Reached r k root 0x20146f) :
    Changed r k root 0x201472 1 (reg (stage r k) 1 - reg (stage r k) 0) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨_,step,e⟩ := plain h 0x201472
    (sub_r64_r64_effect_step 0x20146f 0x48 0xc1 (by decide) rfl)
    (sub_r64_r64_effect_exact 0x20146f 0x48 0xc1 (by decide) rfl) h.pc b20146f rfl rfl
  exact Fetched.change step o e.writes fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1, .flags, .rip]; simp; exact ne) rfl

theorem bytesOfPages (o : Ordinary r) (h : Reached r k root 0x205791) :
    Changed r k root 0x205795 2 (reg (stage r k) 2 <<< 12) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨_,step,e⟩ := plain h 0x205795
    (shl_r64_imm8_effect_step 0x205791 0x48 0xe2 0x0c (by decide) rfl rfl)
    (shl_r64_imm8_effect_exact 0x205791 0x48 0xe2 0x0c (by decide) rfl rfl) h.pc b205791 rfl rfl
  exact Fetched.change step o e.writes fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2, .flags, .rip]; simp; exact ne) rfl

theorem compareCapacity (o : Ordinary r) (h : Reached r k root 0x20579f)
    (rd : Backed (r.state k).cpu.external ((reg (stage r k) 8 <<< 3) + 0x20d0a0) 8) :
    Retained r k root 0x2057a7 ∧ flags (stage r (k+1)) = cmpSpec (reg (stage r k) 2)
      (memLoad (r.state k).cpu.external ((reg (stage r k) 8 <<< 3) + 0x20d0a0) 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have b := rd.busData
  obtain ⟨t,step,e⟩ := plain h 0x2057a7
    (cmp_r64_m64_effect_step_data 0x20579f 0x4a (by decide) 2 (.abs (some 8) 3 0x20d0a0) (by decide) rfl rfl)
    (cmp_r64_m64_effect_exact_data 0x20579f 0x4a (by decide) 2 (.abs (some 8) 3 0x20d0a0) (by decide) rfl rfl)
    ⟨h.pc,b.limit,b⟩ b20579f rfl rfl
  refine ⟨Fetched.keep step o (fun j => e.agrees.agree (.reg j) (by simp) rfl), ?_⟩
  rw [(Fetched.result step o).next o]
  have z : flags t = cmpSpec (reg (stage r k) 2)
      (memLoad (stage r k).external ((reg (stage r k) 8 <<< 3) + 0x20d0a0) 64) := exactFlags e.flags
  change flags t = _
  rw [z, Backed.load (n := 64) b, stage_ram]

def imagePages (m : Ram) (s : Fin 16) := memLoad m (Roles.procAddr s + 760) 64
def imageCapacity (m : Ram) (s : Fin 16) := memLoad m ((num s.val <<< 3) + 0x20d0a0) 64
def ImageCountTooLarge (m : Ram) (dst src : Fin 16) : Prop :=
  (imageCapacity m dst).toNat < (imagePages m src <<< 12).toNat

instance (m : Ram) (dst src : Fin 16) : Decidable (ImageCountTooLarge m dst src) := by
  unfold ImageCountTooLarge; infer_instance

end Channel
end JobChannel.HTTPS.Agent.Low
