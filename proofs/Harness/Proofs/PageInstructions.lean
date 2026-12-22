import Harness.Proofs.ForkRemote
import X86Proofs.Instructions.Test.Generated.R8Imm8.Triple
import X86Proofs.Instructions.And.Generated.RR.Triple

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

theorem op206f9b (o : Ordinary r) (h : Reached r k root 0x206f9b) :
    Changed r k root 0x206fa5 0 (Direct.directOffset) := by
  letI := binding r k; letI : MemoryLayout Uart.Bus := layout; letI := fetch root; letI := data root
  obtain ⟨_,step,e⟩ := plain h 0x206fa5
    (mov_r64_imm64_effect_step 0x206f9b 0x48 0xb8 (by decide) (by unfold MovImmOpcode; decide) 0xffff800000000000)
    (mov_r64_imm64_effect_exact 0x206f9b 0x48 0xb8 (by decide) (by unfold MovImmOpcode; decide) 0xffff800000000000) h.pc b206f9b rfl rfl
  exact Fetched.change step o e.writes fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0, .rip]; simp; exact ne) rfl

theorem op20bbb7 (o : Ordinary r) (h : Reached r k root 0x20bbb7) :
    Changed r k root 0x20bbc1 7 (0xffff800000003000) := by
  letI := binding r k; letI : MemoryLayout Uart.Bus := layout; letI := fetch root; letI := data root
  obtain ⟨_,step,e⟩ := plain h 0x20bbc1
    (mov_r64_imm64_effect_step 0x20bbb7 0x48 0xbf (by decide) (by unfold MovImmOpcode; decide) 0xffff800000003000)
    (mov_r64_imm64_effect_exact 0x20bbb7 0x48 0xbf (by decide) (by unfold MovImmOpcode; decide) 0xffff800000003000) h.pc b20bbb7 rfl rfl
  exact Fetched.change step o e.writes fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7, .rip]; simp; exact ne) rfl

theorem op20bc86 (o : Ordinary r) (h : Reached r k root 0x20bc86) :
    Changed r k root 0x20bc90 0 (0xffffffffff000) := by
  letI := binding r k; letI : MemoryLayout Uart.Bus := layout; letI := fetch root; letI := data root
  obtain ⟨_,step,e⟩ := plain h 0x20bc90
    (mov_r64_imm64_effect_step 0x20bc86 0x48 0xb8 (by decide) (by unfold MovImmOpcode; decide) 0xffffffffff000)
    (mov_r64_imm64_effect_exact 0x20bc86 0x48 0xb8 (by decide) (by unfold MovImmOpcode; decide) 0xffffffffff000) h.pc b20bc86 rfl rfl
  exact Fetched.change step o e.writes fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0, .rip]; simp; exact ne) rfl

theorem op206fb7 (o : Ordinary r) (h : Reached r k root 0x206fb7) :
    Changed r k root 0x206fba 0 (reg (stage r k) 0 + reg (stage r k) 6) := by
  letI := binding r k; letI : MemoryLayout Uart.Bus := layout; letI := fetch root; letI := data root
  obtain ⟨_,step,e⟩ := plain h 0x206fba
    (add_r64_r64_effect_step 0x206fb7 0x48 0xf0 (by decide) rfl)
    (add_r64_r64_effect_exact 0x206fb7 0x48 0xf0 (by decide) rfl) h.pc b206fb7 rfl rfl
  exact Fetched.change step o e.writes fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0, .flags, .rip]; simp; exact ne) rfl

theorem op20bc15 (o : Ordinary r) (h : Reached r k root 0x20bc15) :
    Changed r k root 0x20bc18 12 (reg (stage r k) 12 + reg (stage r k) 7) := by
  letI := binding r k; letI : MemoryLayout Uart.Bus := layout; letI := fetch root; letI := data root
  obtain ⟨_,step,e⟩ := plain h 0x20bc18
    (add_r64_r64_effect_step 0x20bc15 0x49 0xfc (by decide) rfl)
    (add_r64_r64_effect_exact 0x20bc15 0x49 0xfc (by decide) rfl) h.pc b20bc15 rfl rfl
  exact Fetched.change step o e.writes fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 12, .flags, .rip]; simp; exact ne) rfl

theorem op20bc90 (o : Ordinary r) (h : Reached r k root 0x20bc90) :
    Changed r k root 0x20bc93 6 (reg (stage r k) 6 &&& reg (stage r k) 0) := by
  letI := binding r k; letI : MemoryLayout Uart.Bus := layout; letI := fetch root; letI := data root
  obtain ⟨_,step,e⟩ := plain h 0x20bc93
    (and_r64_r64_effect_step 0x20bc90 0x48 0xc6 (by decide) rfl)
    (and_r64_r64_effect_exact 0x20bc90 0x48 0xc6 (by decide) rfl) h.pc b20bc90 rfl rfl
  exact Fetched.change step o e.writes fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6, .flags, .rip]; simp; exact ne) rfl

theorem op206fac (o : Ordinary r) (h : Reached r k root 0x206fac) :
    Changed r k root 0x206fb0 1 (if cc (stage r k) 4 then reg (stage r k) 7 else reg (stage r k) 1) := by
  letI := binding r k; letI : MemoryLayout Uart.Bus := layout; letI := fetch root; letI := data root
  obtain ⟨_,step,e⟩ := plain h 0x206fb0
    (cmov_r64_r64_effect_step 0x206fac 4 0x48 (by decide) 0xcf rfl (cc (stage r k) 4))
    (cmov_r64_r64_effect_exact 0x206fac 4 0x48 (by decide) 0xcf rfl (cc (stage r k) 4)) ⟨h.pc,rfl⟩ b206fac rfl rfl
  exact Fetched.change step o e.writes fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1, .rip]; simp; exact ne) rfl

theorem op206fbd (o : Ordinary r) (h : Reached r k root 0x206fbd) :
    Changed r k root 0x206fc1 0 (if cc (stage r k) 4 then reg (stage r k) 6 else reg (stage r k) 0) := by
  letI := binding r k; letI : MemoryLayout Uart.Bus := layout; letI := fetch root; letI := data root
  obtain ⟨_,step,e⟩ := plain h 0x206fc1
    (cmov_r64_r64_effect_step 0x206fbd 4 0x48 (by decide) 0xc6 rfl (cc (stage r k) 4))
    (cmov_r64_r64_effect_exact 0x206fbd 4 0x48 (by decide) 0xc6 rfl (cc (stage r k) 4)) ⟨h.pc,rfl⟩ b206fbd rfl rfl
  exact Fetched.change step o e.writes fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0, .rip]; simp; exact ne) rfl

theorem op20bc1b (o : Ordinary r) (h : Reached r k root 0x20bc1b) :
    Changed r k root 0x20bc1f 12 (if cc (stage r k) 4 then reg (stage r k) 1 else reg (stage r k) 12) := by
  letI := binding r k; letI : MemoryLayout Uart.Bus := layout; letI := fetch root; letI := data root
  obtain ⟨_,step,e⟩ := plain h 0x20bc1f
    (cmov_r64_r64_effect_step 0x20bc1b 4 0x4c (by decide) 0xe1 rfl (cc (stage r k) 4))
    (cmov_r64_r64_effect_exact 0x20bc1b 4 0x4c (by decide) 0xe1 rfl (cc (stage r k) 4)) ⟨h.pc,rfl⟩ b20bc1b rfl rfl
  exact Fetched.change step o e.writes fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 12, .rip]; simp; exact ne) rfl

theorem op20bc40 (o : Ordinary r) (h : Reached r k root 0x20bc40) :
    Changed r k root 0x20bc44 13 (if cc (stage r k) 4 then reg (stage r k) 1 else reg (stage r k) 13) := by
  letI := binding r k; letI : MemoryLayout Uart.Bus := layout; letI := fetch root; letI := data root
  obtain ⟨_,step,e⟩ := plain h 0x20bc44
    (cmov_r64_r64_effect_step 0x20bc40 4 0x4c (by decide) 0xe9 rfl (cc (stage r k) 4))
    (cmov_r64_r64_effect_exact 0x20bc40 4 0x4c (by decide) 0xe9 rfl (cc (stage r k) 4)) ⟨h.pc,rfl⟩ b20bc40 rfl rfl
  exact Fetched.change step o e.writes fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 13, .rip]; simp; exact ne) rfl

theorem alignPage (o : Ordinary r) (h : Reached r k root 0x206fc3) :
    Retained r k root 0x206fd0 := by
  letI := binding r k; letI : MemoryLayout Uart.Bus := layout; letI := fetch root; letI := data root
  obtain ⟨_,step,e⟩ := plain h 0x206fd0
    (nop_m_effect_step 0x206fc3 [0x66,0x66,0x66,0x66,0x2e] (by decide) (by decide)
      (.sib 0 (some 0) 0 (.d32 0)) (by decide) (by decide) (by decide))
    (nop_m_effect_exact 0x206fc3 [0x66,0x66,0x66,0x66,0x2e] (by decide) (by decide)
      (.sib 0 (some 0) 0 (.d32 0)) (by decide) (by decide) (by decide)) h.pc b206fc3 rfl rfl
  exact Fetched.keep step o (fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl)

def inactivePte (v : Word) := v.setWidth 8 &&& 1#8 = 0
instance (v : Word) : Decidable (inactivePte v) := by unfold inactivePte; infer_instance

theorem testPage (o : Ordinary r) (h : Reached r k root 0x20bc80) :
    Retained r k root 0x20bc84 ∧
      cc (stage r (k+1)) 4 = decide (inactivePte (reg (stage r k) 6)) := by
  letI := binding r k; letI : MemoryLayout Uart.Bus := layout; letI := fetch root; letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x20bc84
    (test_r8_imm8_effect_step 0x20bc80 0x40 0xc6 1 (by decide) rfl rfl)
    (test_r8_imm8_effect_exact 0x20bc80 0x40 0xc6 1 (by decide) rfl rfl) h.pc b20bc80 rfl rfl
  refine ⟨Fetched.keep step o (fun j => e.agrees.agree (.reg j) (by simp) rfl),?_⟩
  rw [(Fetched.result step o).next o]
  have z : (flags t).ZF = (((reg (stage r k) 6).setWidth 8 &&& 1#8) == 0) := e.flags.2.2.2.1
  change cc t 4 = _
  rw [cc,condHolds_4,z,Bool.eq_iff_iff,beq_iff_eq,decide_eq_true_eq]; rfl

theorem op20bd1a (o : Ordinary r) (h : Reached r k root 0x20bd1a) :
    Changed r k root 0x20bd24 0 (0xffffffffff000) := by
  letI := binding r k; letI : MemoryLayout Uart.Bus := layout; letI := fetch root; letI := data root
  obtain ⟨_,step,e⟩ := plain h 0x20bd24
    (mov_r64_imm64_effect_step 0x20bd1a 0x48 0xb8 (by decide) (by unfold MovImmOpcode; decide) 0xffffffffff000)
    (mov_r64_imm64_effect_exact 0x20bd1a 0x48 0xb8 (by decide) (by unfold MovImmOpcode; decide) 0xffffffffff000) h.pc b20bd1a rfl rfl
  exact Fetched.change step o e.writes fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0, .rip]; simp; exact ne) rfl

theorem op20bd24 (o : Ordinary r) (h : Reached r k root 0x20bd24) :
    Changed r k root 0x20bd27 15 (reg (stage r k) 15 &&& reg (stage r k) 0) := by
  letI := binding r k; letI : MemoryLayout Uart.Bus := layout; letI := fetch root; letI := data root
  obtain ⟨_,step,e⟩ := plain h 0x20bd27
    (and_r64_r64_effect_step 0x20bd24 0x49 0xc7 (by decide) rfl)
    (and_r64_r64_effect_exact 0x20bd24 0x49 0xc7 (by decide) rfl) h.pc b20bd24 rfl rfl
  exact Fetched.change step o e.writes fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 15, .flags, .rip]; simp; exact ne) rfl

theorem testHugePage (o : Ordinary r) (h : Reached r k root 0x20bd14) :
    Retained r k root 0x20bd18 ∧
      cc (stage r (k+1)) 4 = decide (inactivePte (reg (stage r k) 15)) := by
  letI := binding r k; letI : MemoryLayout Uart.Bus := layout; letI := fetch root; letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x20bd18
    (test_r8_imm8_effect_step 0x20bd14 0x41 0xc7 1 (by decide) rfl rfl)
    (test_r8_imm8_effect_exact 0x20bd14 0x41 0xc7 1 (by decide) rfl rfl) h.pc b20bd14 rfl rfl
  refine ⟨Fetched.keep step o (fun j => e.agrees.agree (.reg j) (by simp) rfl),?_⟩
  rw [(Fetched.result step o).next o]
  have z : (flags t).ZF = (((reg (stage r k) 15).setWidth 8 &&& 1#8) == 0) := e.flags.2.2.2.1
  change cc t 4 = _
  rw [cc,condHolds_4,z,Bool.eq_iff_iff,beq_iff_eq,decide_eq_true_eq]; rfl

theorem pageSelect (x : Word) :
    (if decide (x >>> 32 = 0) then x else x + Direct.directOffset) = Direct.virtualAt x := by
  have iff : x >>> 32 = 0 ↔ x.toNat < 2^32 := by
    rw [←BitVec.toNat_inj,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
    change _ = 0 ↔ _
    omega
  simp only [Direct.virtualAt,decide_eq_true_eq,iff]

theorem pageStartRegs (o : Ordinary r) (h : Reached r k root 0x206f91) :
    Reached r (k+14) root 0x206fd0 ∧ Still r k (k+14) ∧
    reg (stage r (k+14)) 1 = Direct.virtualAt (reg (stage r k) 7) ∧
    reg (stage r (k+14)) 0 = Direct.virtualAt (reg (stage r k) 6) ∧
    reg (stage r (k+14)) 2 = num 0 ∧
    (∀ j, j ≠ 0 → j ≠ 1 → j ≠ 2 → j ≠ 5 → reg (stage r (k+14)) j = reg (stage r k) j) := by
  have a : Changed r k root 0x206f94 5 (reg (stage r k) 4) :=
    mov64RRStep o h 0x48 0xe5 (by decide) rfl b206f91
  have b : Changed r (k+1) root 0x206f97 2 (reg (stage r (k+1)) 7) :=
    mov64RRStep o a.dest 0x48 0xfa (by decide) rfl b206f94
  have c : Changed r (k+2) root 0x206f9b 2 (reg (stage r (k+2)) 2 >>> 32) :=
    (Trap.shr64Imm8Step o b.dest 0x48 0xea 32 (by decide) rfl rfl b206f97).1
  have d := op206f9b o c.dest
  have e := lea64Step o d.dest 0x48 (by decide) 1 (.sib 7 (some 0) 0 .none) (by decide) rfl rfl b206fa5
  have addr : reg (stage r (k+5)) 1 = reg (stage r k) 7 + Direct.directOffset := by
    refine e.val.trans ?_
    change reg (stage r (k+4)) 7 + (reg (stage r (k+4)) 0 <<< 0) + 0#64 = _
    rw [BitVec.shiftLeft_zero,BitVec.add_zero,d.val,d.other 7 (by decide),c.other 7 (by decide),
      b.other 7 (by decide),a.other 7 (by decide)]
  obtain ⟨f,z⟩ := Transfer.testDx o e.dest b206fa9
  have g := op206fac o f.dest
  have dst : reg (stage r (k+7)) 1 = Direct.virtualAt (reg (stage r k) 7) := by
    rw [g.val,z,f.regs,f.regs,addr,e.other 2 (by decide),d.other 2 (by decide),c.val,b.val,
      e.other 7 (by decide),d.other 7 (by decide),c.other 7 (by decide),b.other 7 (by decide),a.other 7 (by decide)]
    exact pageSelect _
  have h1 : Changed r (k+7) root 0x206fb3 2 (reg (stage r (k+7)) 6) :=
    mov64RRStep o g.dest 0x48 0xf2 (by decide) rfl b206fb0
  have h2 : Changed r (k+8) root 0x206fb7 2 (reg (stage r (k+8)) 2 >>> 32) :=
    (Trap.shr64Imm8Step o h1.dest 0x48 0xea 32 (by decide) rfl rfl b206fb3).1
  have h3 := op206fb7 o h2.dest
  obtain ⟨h4,z'⟩ := Transfer.testDx o h3.dest b206fba
  have h5 := op206fbd o h4.dest
  have h6 : Changed r (k+12) root 0x206fc3 2 0 := xor32SelfStep o h5.dest 0xd2 rfl rfl b206fc1
  have h7 := alignPage o h6.dest
  have first := ((a.still.trans b.still).trans (c.still.trans d.still)).trans (e.still.trans (f.still.trans g.still))
  have rest := ((h1.still.trans h2.still).trans (h3.still.trans h4.still)).trans
    (h5.still.trans (h6.still.trans h7.still))
  refine ⟨h7.dest,first.trans rest,?_,?_,(h7.regs 2).trans h6.val,?_⟩
  · rw [h7.regs,h6.other 1 (by decide),h5.other 1 (by decide),h4.regs,h3.other 1 (by decide),
      h2.other 1 (by decide),h1.other 1 (by decide),dst]
  · rw [h7.regs,h6.other 0 (by decide),h5.val,z',h4.regs,h4.regs,h3.val,h3.other 2 (by decide),
      h3.other 6 (by decide),h2.val,h2.other 0 (by decide),h2.other 6 (by decide),h1.val,
      h1.other 0 (by decide),h1.other 6 (by decide),g.other 0 (by decide),g.other 6 (by decide),
      f.regs,f.regs,e.other 0 (by decide),e.other 6 (by decide),d.val,d.other 6 (by decide),
      c.other 6 (by decide),b.other 6 (by decide),a.other 6 (by decide),BitVec.add_comm Direct.directOffset]
    exact pageSelect _
  · intro j n0 n1 n2 n5
    rw [h7.regs,h6.other j n2,h5.other j n0,h4.regs,h3.other j n0,h2.other j n2,h1.other j n2,
      g.other j n1,f.regs,e.other j n1,d.other j n0,c.other j n2,b.other j n2,a.other j n5]

end Channel
end JobChannel.HTTPS.Agent.Low
