import Harness.Proofs.VmFixedMap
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

theorem scanFirstFree (o : Ordinary r) (h : Here r k root 0x20b841) (c : Bool)
    (hc : cc (stage r k) 4 = c) :
    Put r k root 0x20b845 13 (mergeGPR 8 (if c then 1#8 else 0#8) (R r k 13)) ∧
    flags (stage r (k+1)) = flags (stage r k) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h.dest 0x20b845
    (setcc_r8_rex_effect_step 0x20b841 4 0x41 (by decide) 0xc5 rfl c)
    (setcc_r8_rex_effect_exact 0x20b841 4 0x41 (by decide) 0xc5 rfl c)
    ⟨h.dest.pc,hc⟩ bytes20b841 rfl rfl
  refine ⟨put h.bank (Fetched.change step o e.writes ?_),?_⟩
  · intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 13,.rip]; simp; exact ne) rfl
  · rw [(Fetched.result step o).next o]
    exact e.agrees.agree .flags (by change _ ∉ [Component.reg 13,.rip]; decide) rfl

theorem scanLimitTag (o : Ordinary r) (h : Here r k root 0x20b863) (c : Bool)
    (hc : cc (stage r k) 7 = c) :
    Put r k root 0x20b867 12 (mergeGPR 8 (if c then 1#8 else 0#8) (R r k 12)) ∧
    flags (stage r (k+1)) = flags (stage r k) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h.dest 0x20b867
    (setcc_r8_rex_effect_step 0x20b863 7 0x41 (by decide) 0xc4 rfl c)
    (setcc_r8_rex_effect_exact 0x20b863 7 0x41 (by decide) 0xc4 rfl c)
    ⟨h.dest.pc,hc⟩ bytes20b863 rfl rfl
  refine ⟨put h.bank (Fetched.change step o e.writes ?_),?_⟩
  · intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 12,.rip]; simp; exact ne) rfl
  · rw [(Fetched.result step o).next o]
    exact e.agrees.agree .flags (by change _ ∉ [Component.reg 12,.rip]; decide) rfl

theorem testScanLimit (o : Ordinary r) (h : Reached r k root p) (part : Slice p [0x45,0x84,0xe4]) :
    Retained r k root (p+3) ∧
      cc (stage r (k+1)) 4 = decide ((reg (stage r k) 12).setWidth 8 = 0) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h (p+3)
    (test_r8_r8_rex_effect_step p 0x45 0xe4 (by decide) rfl)
    (test_r8_r8_rex_effect_exact p 0x45 0xe4 (by decide) rfl)
    h.pc part rfl rfl
  have zero : (flags t).ZF = (((reg (stage r k) 12).setWidth 8 &&& (reg (stage r k) 12).setWidth 8) == 0) := e.flags.2.2.2.1
  refine ⟨Fetched.keep step o (fun j => e.agrees.agree (.reg j) (by simp) rfl),?_⟩
  rw [(Fetched.result step o).next o]
  change cc t 4 = decide ((reg (stage r k) 12).setWidth 8 = 0)
  rw [cc,condHolds_4,zero,BitVec.and_self,Bool.eq_iff_iff,beq_iff_eq,decide_eq_true_eq]

theorem scanNop (o : Ordinary r) (h : Here r k root 0x20b85a) :
    Keep r k root 0x20b860 := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  let am : AddrMode := .sib 0 (some 0) 0 (.d8 0)
  let pre : List UInt8 := [0x66]
  have hlen : nopMemLen pre am = 6 := by decide
  obtain ⟨t,step,e⟩ := plain h.dest 0x20b860
    (nop_m_effect_step 0x20b85a pre (by decide) (by decide) am (by decide) (by decide) (by decide))
    (nop_m_effect_exact 0x20b85a pre (by decide) (by decide) am (by decide) (by decide) (by decide))
    h.dest.pc (by rw [show encodeNopM pre am = [0x66,0x0f,0x1f,0x44,0,0] by decide]; exact bytes20b85a) (by rw [hlen]; rfl) rfl
  exact keep h.bank (Fetched.keep step o (fun j => e.agrees.agree (.reg j) (by simp) rfl))

theorem firstPageBytes (o : Ordinary r) (h : Here r k root 0x20b845) :
    Put r k root 0x20b849 13 (((R r k 13).setWidth 32 <<< 12).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨_,edge,e⟩ := plain h.dest 0x20b849
    (shl_r32_imm8_rex_effect_step 0x20b845 0x41 0xe5 12 (by decide) rfl rfl)
    (shl_r32_imm8_rex_effect_exact 0x20b845 0x41 0xe5 12 (by decide) rfl rfl)
    h.dest.pc bytes20b845 rfl rfl
  refine put h.bank (Fetched.change edge o e.writes ?_)
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 13,.flags,.rip]; simp; exact ne) rfl

end VmClock
end JobChannel.HTTPS.Agent.Low
