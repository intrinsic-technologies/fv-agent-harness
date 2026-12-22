import Harness.Proofs.TableAccess
import Harness.Proofs.HybridBytes
import X86Proofs.Instructions.And.Generated.Imm32.Triple
import X86Proofs.Instructions.And.Generated.RR.Triple
import X86Proofs.Instructions.Or.Generated.RR.Triple
import X86Proofs.Instructions.Shl.Generated.R.Triple
import X86Proofs.Instructions.Shr.Generated.R.Triple
import X86Proofs.Instructions.Test.Generated.RR.Triple
import X86Proofs.Instructions.Test.Generated.Imm32.Triple
import X86Proofs.Instructions.Test.Generated.R8Imm8.Triple
import X86Proofs.Instructions.Test.Generated.AccImm8.Triple
import X86Proofs.Instructions.Not.Generated.R.Triple
import X86Proofs.Instructions.Cmp.Generated.Imm8.Triple
import X86Proofs.Instructions.Cmp.Generated.Imm32.Triple
import X86Proofs.Instructions.Cmp.Generated.RR.Triple
import X86Proofs.Instructions.Xor.Generated.RR.Triple
import X86Proofs.Instructions.Cmov.Generated.RR.Triple
import X86Proofs.Instructions.Imul.Generated.RRImm32.Triple
import X86Proofs.Instructions.Add.Generated.Imm32.Triple
import X86Proofs.Instructions.Add.Generated.RR.Triple
import X86Proofs.Instructions.Sub.Generated.RR.Triple
import X86Proofs.Instructions.Mov.Triple
import X86Proofs.Instructions.MovLoad.Triple
import X86Proofs.Instructions.Mov.Generated.R8.Triple
import X86Proofs.Instructions.Lea.Triple
import X86Proofs.Instructions.NopMem.Triple
import X86Proofs.Instructions.Setcc.Generated.R8.Triple
import Harness.Proofs.ImageLoop
import X86Proofs.Instructions.Sar.Generated.R.Triple
import X86Proofs.Instructions.Imul.Generated.RR.Triple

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
open ForkBytes Dispatch
open Sched (M R)
variable {a b p q x y : Word} {i j n u : Nat} {src dst : Fin 16}

theorem op20576a (o : Ordinary r) (h : Reached r k root 0x20576a) :
    Changed r k root 0x20576d 0 (reg (stage r k) 7) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x20576d
    (mov_r64_r64_effect_step 0x20576a 0x48 0xf8 (by decide) rfl)
    (mov_r64_r64_effect_exact 0x20576a 0x48 0xf8 (by decide) rfl)
    h.pc b20576a rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem op20576d (o : Ordinary r) (h : Reached r k root 0x20576d) :
    Changed r k root 0x205772 1 (0x20d210) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x205772
    (mov_r32_imm32_effect_step 0x20576d 0xb9 (by unfold MovImmOpcode; decide) 0x20d210)
    (mov_r32_imm32_effect_exact 0x20576d 0xb9 (by unfold MovImmOpcode; decide) 0x20d210)
    h.pc b20576d rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl

theorem op205772 (o : Ordinary r) (h : Reached r k root 0x205772) :
    Changed r k root 0x205775 2 (reg (stage r k) 7) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x205775
    (mov_r64_r64_effect_step 0x205772 0x48 0xfa (by decide) rfl)
    (mov_r64_r64_effect_exact 0x205772 0x48 0xfa (by decide) rfl)
    h.pc b205772 rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

theorem op205775 (o : Ordinary r) (h : Reached r k root 0x205775) :
    Changed r k root 0x205778 2 (reg (stage r k) 2 - reg (stage r k) 1) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x205778
    (sub_r64_r64_effect_step 0x205775 0x48 0xca (by decide) rfl)
    (sub_r64_r64_effect_exact 0x205775 0x48 0xca (by decide) rfl)
    h.pc b205775 rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.flags,.rip]; simp; exact ne) rfl

theorem op205778 (o : Ordinary r) (h : Reached r k root 0x205778) :
    Changed r k root 0x20577c 2 ((reg (stage r k) 2).sshiftRight 4) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x20577c
    (sar_r64_imm8_effect_step 0x205778 0x48 0xfa 0x4 (by decide) rfl rfl)
    (sar_r64_imm8_effect_exact 0x205778 0x48 0xfa 0x4 (by decide) rfl rfl)
    h.pc b205778 rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.flags,.rip]; simp; exact ne) rfl

theorem op20577c (o : Ordinary r) (h : Reached r k root 0x20577c) :
    Changed r k root 0x205786 7 (0x823ee08fb823ee09) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x205786
    (mov_r64_imm64_effect_step 0x20577c 0x48 0xbf (by decide) (by unfold MovImmOpcode; decide) 0x823ee08fb823ee09)
    (mov_r64_imm64_effect_exact 0x20577c 0x48 0xbf (by decide) (by unfold MovImmOpcode; decide) 0x823ee08fb823ee09)
    h.pc b20577c rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

theorem op205786 (o : Ordinary r) (h : Reached r k root 0x205786) :
    Changed r k root 0x20578a 7 (BitVec.ofInt 64 ((reg (stage r k) 7).toInt * (reg (stage r k) 2).toInt)) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x20578a
    (imul_r64_r64_effect_step 0x205786 0x48 (by decide) 0xfa rfl)
    (imul_r64_r64_effect_exact 0x205786 0x48 (by decide) 0xfa rfl)
    h.pc b205786 rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.flags,.rip]; simp; exact ne) rfl

theorem op20578a (o : Ordinary r) (h : Reached r k root 0x20578a)
    (rd : Backed (r.state k).cpu.external (reg (stage r k) 6 + 0x2f8) 8) :
    Changed r k root 0x205791 2 (memLoad (r.state k).cpu.external (reg (stage r k) 6 + 0x2f8) 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have rd := rd.busData
  obtain ⟨t,step,e⟩ := plain h 0x205791
    (mov_r64_m64_effect_step_data 0x20578a 0x48 (by decide) 2 (.base 6 (.d32 0x2f8)) (by decide) rfl rfl)
    (mov_r64_m64_effect_exact_data 0x20578a 0x48 (by decide) 2 (.base 6 (.d32 0x2f8)) (by decide) rfl rfl)
    ⟨h.pc,rd.limit,rd⟩ b20578a rfl rfl
  have val : reg t 2 = memLoad (stage r k).external (reg (stage r k) 6 + 0x2f8) 64 := e.writes
  rw [Backed.load (n := 64) rd,stage_ram] at val
  refine Fetched.change step o val ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

theorem op205795 (o : Ordinary r) (h : Reached r k root 0x205795) :
    Changed r k root 0x205798 8 ((lo (stage r k) 7).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x205798
    (mov_r32_r32_rex_effect_step 0x205795 0x41 0xf8 (by decide) rfl)
    (mov_r32_r32_rex_effect_exact 0x205795 0x41 0xf8 (by decide) rfl)
    h.pc b205795 rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 8,.rip]; simp; exact ne) rfl

theorem op205798 (o : Ordinary r) (h : Reached r k root 0x205798) :
    Changed r k root 0x20579f 3 (0xfffffffffffffff4) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x20579f
    (mov_r64_imm32_effect_step 0x205798 0x48 0xc3 (by decide) rfl rfl 0xfffffff4)
    (mov_r64_imm32_effect_exact 0x205798 0x48 0xc3 (by decide) rfl rfl 0xfffffff4)
    h.pc b205798 rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 3,.rip]; simp; exact ne) rfl

theorem op2057a9 (o : Ordinary r) (h : Reached r k root 0x2057a9) :
    Changed r k root 0x2057ac 14 (reg (stage r k) 0) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x2057ac
    (mov_r64_r64_effect_step 0x2057a9 0x49 0xc6 (by decide) rfl)
    (mov_r64_r64_effect_exact 0x2057a9 0x49 0xc6 (by decide) rfl)
    h.pc b2057a9 rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 14,.rip]; simp; exact ne) rfl

theorem op2057ac (o : Ordinary r) (h : Reached r k root 0x2057ac) :
    Changed r k root 0x2057af 15 (reg (stage r k) 6) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x2057af
    (mov_r64_r64_effect_step 0x2057ac 0x49 0xf7 (by decide) rfl)
    (mov_r64_r64_effect_exact 0x2057ac 0x49 0xf7 (by decide) rfl)
    h.pc b2057ac rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 15,.rip]; simp; exact ne) rfl

theorem op2057af (o : Ordinary r) (h : Reached r k root 0x2057af) :
    Changed r k root 0x2057b2 0 (reg (stage r k) 6) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x2057b2
    (mov_r64_r64_effect_step 0x2057af 0x48 0xf0 (by decide) rfl)
    (mov_r64_r64_effect_exact 0x2057af 0x48 0xf0 (by decide) rfl)
    h.pc b2057af rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem op2057b2 (o : Ordinary r) (h : Reached r k root 0x2057b2) :
    Changed r k root 0x2057b5 0 (reg (stage r k) 0 - reg (stage r k) 1) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x2057b5
    (sub_r64_r64_effect_step 0x2057b2 0x48 0xc8 (by decide) rfl)
    (sub_r64_r64_effect_exact 0x2057b2 0x48 0xc8 (by decide) rfl)
    h.pc b2057b2 rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

theorem op2057b5 (o : Ordinary r) (h : Reached r k root 0x2057b5) :
    Changed r k root 0x2057b9 0 (reg (stage r k) 0 >>> 4) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x2057b9
    (shr_r64_imm8_effect_step 0x2057b5 0x48 0xe8 0x4 (by decide) rfl rfl)
    (shr_r64_imm8_effect_exact 0x2057b5 0x48 0xe8 0x4 (by decide) rfl rfl)
    h.pc b2057b5 rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

theorem op2057b9 (o : Ordinary r) (h : Reached r k root 0x2057b9) :
    Changed r k root 0x2057bf 6 ((BitVec.ofInt 32 ((lo (stage r k) 0).toInt * (0xb823ee09#32).toInt)).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x2057bf
    (imul_r32_r32_imm32_effect_step 0x2057b9 0xf0 rfl 0xb823ee09)
    (imul_r32_r32_imm32_effect_exact 0x2057b9 0xf0 rfl 0xb823ee09)
    h.pc b2057b9 rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.flags,.rip]; simp; exact ne) rfl

theorem op2057c4 (o : Ordinary r) (h : Reached r k root 0x2057c4) :
    Retained r k root 0x2057c7 ∧
    cc (stage r (k+1)) 4 = decide (reg (stage r k) 0 &&& reg (stage r k) 0 = 0) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x2057c7
    (test_r64_r64_effect_step 0x2057c4 0x48 0xc0 (by decide) rfl)
    (test_r64_r64_effect_exact 0x2057c4 0x48 0xc0 (by decide) rfl)
    h.pc b2057c4 rfl rfl
  have zero : (flags t).ZF = ((reg (stage r k) 0 &&& reg (stage r k) 0) == 0) := e.flags.2.2.2.1
  refine ⟨Fetched.keep step o (fun j => e.agrees.agree (.reg j) (by simp) rfl),?_⟩
  rw [(Fetched.result step o).next o]
  change cc t 4 = decide (reg (stage r k) 0 &&& reg (stage r k) 0 = 0)
  rw [cc,condHolds_4,zero,Bool.eq_iff_iff,beq_iff_eq,decide_eq_true_eq]

theorem op2057c9 (o : Ordinary r) (h : Reached r k root 0x2057c9)
    (rd : Backed (r.state k).cpu.external (reg (stage r k) 15 + 0x2f8) 8) :
    Changed r k root 0x2057d0 0 (memLoad (r.state k).cpu.external (reg (stage r k) 15 + 0x2f8) 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have rd := rd.busData
  obtain ⟨t,step,e⟩ := plain h 0x2057d0
    (mov_r64_m64_effect_step_data 0x2057c9 0x49 (by decide) 0 (.base 15 (.d32 0x2f8)) (by decide) rfl rfl)
    (mov_r64_m64_effect_exact_data 0x2057c9 0x49 (by decide) 0 (.base 15 (.d32 0x2f8)) (by decide) rfl rfl)
    ⟨h.pc,rd.limit,rd⟩ b2057c9 rfl rfl
  have val : reg t 0 = memLoad (stage r k).external (reg (stage r k) 15 + 0x2f8) 64 := e.writes
  rw [Backed.load (n := 64) rd,stage_ram] at val
  refine Fetched.change step o val ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem op2057d7 (o : Ordinary r) (h : Reached r k root 0x2057d7) :
    Changed r k root 0x2057d9 3 (0) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x2057d9
    (xor_r32_r32_effect_step 0x2057d7 0xdb rfl)
    (xor_r32_r32_effect_exact 0x2057d7 0xdb rfl)
    h.pc b2057d7 rfl rfl
  have val : reg t 3 = (lo (stage r k) 3 ^^^ lo (stage r k) 3).setWidth 64 := e.writes
  rw [BitVec.xor_self] at val
  refine Fetched.change step o val ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 3,.flags,.rip]; simp; exact ne) rfl

end Channel
end JobChannel.HTTPS.Agent.Low
