import Harness.Proofs.VmLookup
import X86Proofs.Instructions.Shl.Generated.R.Triple
import X86Proofs.Instructions.Sub.Generated.RR.Triple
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
open Device Pipes Loop Sched SchedVendor X86Proofs.VM
variable {r : KernelRun} {k l n i : Nat} {p q sp ret root w a : Word} {slot : Fin 16}

namespace VmClock

theorem shl64Imm8Step (o : Ordinary r) (h : Reached r k root p) (rex modrm imm : UInt8)
    (hrex : RexWPrefix rex.toBitVec) (hmod : modrmMod modrm = 3) (hreg : modrmReg modrm = 4)
    (part : Slice p [rex, 0xC1, modrm, imm]) :
    let d := gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm)
    let c := shiftCount 64 imm.toBitVec
    let resVal := reg (stage r k) d <<< c
    Changed r k root (p + 4) d resVal ∧
    (c ≠ 0 → cc (stage r (k+1)) 5 = !(resVal == 0)) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t, step, e⟩ := plain h (p + 4)
    (shl_r64_imm8_effect_step p rex modrm imm hrex hmod hreg)
    (shl_r64_imm8_effect_exact p rex modrm imm hrex hmod hreg) h.pc part rfl rfl
  have chg : Changed r k root (p + 4) (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm))
      (reg (stage r k) (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm)) <<< shiftCount 64 imm.toBitVec) :=
    Fetched.change step o e.writes (fun j ne =>
      e.agrees.agree (.reg j) (by change _ ∉ [Component.reg _, .flags, .rip]; simp; exact ne) rfl)
  refine ⟨chg, fun hc => ?_⟩
  have hzf : (StatusFlags.ofRFLAGS (stage r (k+1)).RFLAGS).ZF =
      ((reg (stage r k) (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm)) <<< shiftCount 64 imm.toBitVec) == 0) := by
    rw [(Fetched.result step o).next o]
    have hf := e.flags.2.2.2.1
    simp only [shlFlags, hc, ↓reduceIte, FlagAllows] at hf
    exact hf
  change condHolds 5 (StatusFlags.ofRFLAGS (stage r (k+1)).RFLAGS) = _
  rw [condHolds_5, hzf]

theorem shiftAligned (v : Word) : (v <<< 52 == 0) = decide (v.toNat % 4096 = 0) := by
  rw [Bool.eq_iff_iff,beq_iff_eq,decide_eq_true_eq,←BitVec.toNat_inj,
    BitVec.toNat_shiftLeft,Nat.shiftLeft_eq]
  change v.toNat * 2^52 % 2^64 = 0 ↔ _
  omega

def unmapValid (v len : Word) : Prop :=
  v.toNat % 4096 = 0 ∧ len ≠ 0 ∧ inWindow v ∧ v.toNat + len.toNat ≤ 0x104000000

end VmClock
end JobChannel.HTTPS.Agent.Low
