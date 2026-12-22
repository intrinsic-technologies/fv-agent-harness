import Harness.Proofs.NetTrace
import Harness.Proofs.NetBytes
import X86Proofs.Instructions.Add.Generated.RR.Triple
import X86Proofs.Instructions.Cmp.Generated.RM.Triple
import X86Proofs.Instructions.Cmp.Generated.RR.Triple
import X86Proofs.Instructions.Inc.Generated.R.Triple
import X86Proofs.Instructions.Mov.Triple
import X86Proofs.Instructions.MovLoad.Triple
import X86Proofs.Instructions.Setcc.Generated.R8.Triple
import X86Proofs.Instructions.Sub.Generated.RR.Triple
import X86Proofs.Instructions.Test.Generated.R8.Triple
import X86Proofs.Instructions.Xor.Generated.RR.Triple

set_option autoImplicit false
set_option maxHeartbeats 4000000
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

namespace Net
open Kernel.Spec.PacketFilter
open _root_.JobChannel.HTTPS.Agent.Low.Direct (Flow Protected)
variable {l u : Nat} {sp ret w : Word} {P Q : Word → Prop}

theorem op2077e1 (o : Ordinary r) (h : Reached r k root 0x2077e1) :
    Put r k root 0x2077e4 5 (R r k 4) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x2077e4
    (mov_r64_r64_effect_step 0x2077e1 0x48 0xe5 (by decide) rfl)
    (mov_r64_r64_effect_exact 0x2077e1 0x48 0xe5 (by decide) rfl)
    h.pc code2077e1 rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 5,.rip]; simp; exact ne) rfl

theorem op2077e4 (o : Ordinary r) (h : Reached r k root 0x2077e4)
    {v : BitVec 64} (eq : 0x62a988 = a) (rd0 : Backed (M r k) a 8) (dataEq : D r k a 64 = v) :
    Put r k root 0x2077eb 2 (v) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have rd : Backed (stage r k).external.ram (0x62a988) 8 := by
    rw [eq,stage_ram]; exact rd0
  have read : memLoad (stage r k).external (0x62a988) 64 = v := by
    rw [Backed.load (n := 64) rd,eq,stage_ram]; exact dataEq
  obtain ⟨t,step,e⟩ := plain h 0x2077eb
    (mov_r64_m64_effect_step_data 0x2077e4 0x48 (by decide) 2 (.rip 0x42319d) (by decide) rfl rfl)
    (mov_r64_m64_effect_exact_data 0x2077e4 0x48 (by decide) 2 (.rip 0x42319d) (by decide) rfl rfl)
    ⟨h.pc,rd.limit,rd⟩ code2077e4 rfl rfl
  · refine put step o (e.writes.trans read) ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

theorem op2077eb (o : Ordinary r) (h : Reached r k root 0x2077eb)
    {v : BitVec 64} (eq : 0x62a990 = a) (rd0 : Backed (M r k) a 8) (dataEq : D r k a 64 = v) :
    Put r k root 0x2077f2 1 (v) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have rd : Backed (stage r k).external.ram (0x62a990) 8 := by
    rw [eq,stage_ram]; exact rd0
  have read : memLoad (stage r k).external (0x62a990) 64 = v := by
    rw [Backed.load (n := 64) rd,eq,stage_ram]; exact dataEq
  obtain ⟨t,step,e⟩ := plain h 0x2077f2
    (mov_r64_m64_effect_step_data 0x2077eb 0x48 (by decide) 1 (.rip 0x42319e) (by decide) rfl rfl)
    (mov_r64_m64_effect_exact_data 0x2077eb 0x48 (by decide) 1 (.rip 0x42319e) (by decide) rfl rfl)
    ⟨h.pc,rd.limit,rd⟩ code2077eb rfl rfl
  · refine put step o (e.writes.trans read) ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl

theorem op2077f2 (o : Ordinary r) (h : Reached r k root 0x2077f2)
    {v : BitVec 64} (eq : 0x20c3b0 = a) (rd0 : Backed (M r k) a 8) (dataEq : D r k a 64 = v) :
    Put r k root 0x2077f9 6 (v) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have rd : Backed (stage r k).external.ram (0x20c3b0) 8 := by
    rw [eq,stage_ram]; exact rd0
  have read : memLoad (stage r k).external (0x20c3b0) 64 = v := by
    rw [Backed.load (n := 64) rd,eq,stage_ram]; exact dataEq
  obtain ⟨t,step,e⟩ := plain h 0x2077f9
    (mov_r64_m64_effect_step_data 0x2077f2 0x48 (by decide) 6 (.rip 0x4bb7) (by decide) rfl rfl)
    (mov_r64_m64_effect_exact_data 0x2077f2 0x48 (by decide) 6 (.rip 0x4bb7) (by decide) rfl rfl)
    ⟨h.pc,rd.limit,rd⟩ code2077f2 rfl rfl
  · refine put step o (e.writes.trans read) ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

theorem op2077f9 (o : Ordinary r) (h : Reached r k root 0x2077f9) :
    Put r k root 0x2077fc 6 (R r k 6 - R r k 1) ∧
    cc (stage r (k+1)) 2 = decide ((R r k 6).toNat < (R r k 1).toNat) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x2077fc
    (sub_r64_r64_effect_step 0x2077f9 0x48 0xce (by decide) rfl)
    (sub_r64_r64_effect_exact 0x2077f9 0x48 0xce (by decide) rfl)
    h.pc code2077f9 rfl rfl
  refine ⟨?_,?_⟩
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.flags,.rip]; simp; exact ne) rfl
  rw [(Fetched.result step o).next o]
  exact e.flags.1

theorem op2077fc (o : Ordinary r) (h : Reached r k root 0x2077fc) :
    Put r k root 0x207800 8 (mergeGPR 8 (if cc (stage r k) 2 then 1 else 0) (R r k 8)) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x207800
    (setcc_r8_rex_effect_step 0x2077fc 2 0x41 (by decide) 0xc0 rfl (cc (stage r k) 2))
    (setcc_r8_rex_effect_exact 0x2077fc 2 0x41 (by decide) 0xc0 rfl (cc (stage r k) 2))
    ⟨h.pc,rfl⟩ code2077fc rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 8,.rip]; simp; exact ne) rfl

theorem op207800 (o : Ordinary r) (h : Reached r k root 0x207800) :
    Put r k root 0x207802 0 0 := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x207802
    (xor_r32_r32_effect_step 0x207800 0xc0 rfl)
    (xor_r32_r32_effect_exact 0x207800 0xc0 rfl)
    h.pc code207800 rfl rfl
  · refine put step o (by have z : reg t 0 = ((R r k 0).setWidth 32 ^^^ (R r k 0).setWidth 32).setWidth 64 := e.writes; rw [BitVec.xor_self] at z; exact z) ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

theorem op207802 (o : Ordinary r) (h : Reached r k root 0x207802)
    {v : BitVec 64} (eq : 0x20c3a8 = a) (rd0 : Backed (M r k) a 8) (dataEq : D r k a 64 = v) :
    Keep r k root 0x207809 ∧
    flags (stage r (k+1)) = cmpSpec (R r k 2) (v) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have rd : Backed (stage r k).external.ram (0x20c3a8) 8 := by
    rw [eq,stage_ram]; exact rd0
  have read : memLoad (stage r k).external (0x20c3a8) 64 = v := by
    rw [Backed.load (n := 64) rd,eq,stage_ram]; exact dataEq
  obtain ⟨t,step,e⟩ := plain h 0x207809
    (cmp_r64_m64_effect_step_data 0x207802 0x48 (by decide) 2 (.rip 0x4b9f) (by decide) rfl rfl)
    (cmp_r64_m64_effect_exact_data 0x207802 0x48 (by decide) 2 (.rip 0x4b9f) (by decide) rfl rfl)
    ⟨h.pc,rd.limit,rd⟩ code207802 rfl rfl
  refine ⟨keep step o (fun j => e.agrees.agree (.reg j) (by simp) rfl),?_⟩
  rw [(Fetched.result step o).next o]
  change flags t = cmpSpec (R r k 2) (v)
  rw [← read]
  exact exactFlags e.flags

theorem op20780b (o : Ordinary r) (h : Reached r k root 0x20780b) :
    Keep r k root 0x20780e ∧
    cc (stage r (k+1)) 4 = decide ((R r k 8).setWidth 8 = 0) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x20780e
    (test_r8_r8_rex_effect_step 0x20780b 0x45 0xc0 (by decide) rfl)
    (test_r8_r8_rex_effect_exact 0x20780b 0x45 0xc0 (by decide) rfl)
    h.pc code20780b rfl rfl
  refine ⟨keep step o (fun j => e.agrees.agree (.reg j) (by simp) rfl),?_⟩
  rw [(Fetched.result step o).next o]
  have z : (flags t).ZF = (((R r k 8).setWidth 8 &&& (R r k 8).setWidth 8) == 0) := e.flags.2.2.2.1
  change cc t 4 = _
  rw [cc,condHolds_4,z,BitVec.and_self,Bool.eq_iff_iff,beq_iff_eq,decide_eq_true_eq]

theorem op207810 (o : Ordinary r) (h : Reached r k root 0x207810) :
    Keep r k root 0x207813 ∧
    flags (stage r (k+1)) = cmpSpec (R r k 6) (R r k 7) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x207813
    (cmp_r64_r64_effect_step 0x207810 0x48 0xfe (by decide) rfl)
    (cmp_r64_r64_effect_exact 0x207810 0x48 0xfe (by decide) rfl)
    h.pc code207810 rfl rfl
  refine ⟨keep step o (fun j => e.agrees.agree (.reg j) (by simp) rfl),?_⟩
  rw [(Fetched.result step o).next o]
  exact exactFlags e.flags

theorem op207815 (o : Ordinary r) (h : Reached r k root 0x207815) :
    Put r k root 0x207818 2 (R r k 2 + 1) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x207818
    (inc_r64_effect_step 0x207815 0x48 0xc2 (by decide) rfl rfl)
    (inc_r64_effect_exact 0x207815 0x48 0xc2 (by decide) rfl rfl)
    h.pc code207815 rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.flags,.rip]; simp; exact ne) rfl

theorem op20781f (o : Ordinary r) (h : Reached r k root 0x20781f) :
    Put r k root 0x207822 1 (R r k 1 + R r k 7) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x207822
    (add_r64_r64_effect_step 0x20781f 0x48 0xf9 (by decide) rfl)
    (add_r64_r64_effect_exact 0x20781f 0x48 0xf9 (by decide) rfl)
    h.pc code20781f rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.flags,.rip]; simp; exact ne) rfl

theorem op207829 (o : Ordinary r) (h : Reached r k root 0x207829) :
    Put r k root 0x20782e 0 (0x1) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x20782e
    (mov_r32_imm32_effect_step 0x207829 0xb8 (by unfold MovImmOpcode; decide) 0x1)
    (mov_r32_imm32_effect_exact 0x207829 0xb8 (by unfold MovImmOpcode; decide) 0x1)
    h.pc code207829 rfl rfl
  · refine put step o e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

end Net
end JobChannel.HTTPS.Agent.Low
