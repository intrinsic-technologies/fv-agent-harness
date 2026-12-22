import Harness.Proofs.PipeOpenFileEntry
import X86Proofs.Instructions.Cmp.Generated.MImm8.Triple
import X86Proofs.Instructions.Shl.Generated.R.Triple
import X86Proofs.Instructions.Setcc.Generated.R8.Triple
import X86Proofs.Instructions.Sub.Generated.RM.Triple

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

open Pipes Loop
variable {u l : Nat} {w : Word} {mem mem' : Ram}
variable {d : Harness.Pipe} {wr : Bool} {entry depth : Nat} {ret : Word}
variable {addr asked : Word}

theorem loadField (o : Ordinary r) (h : Reached r k root p) (dst : BitVec 3)
    (am : AddrMode) (hv : am.Valid) (hx : am.rexX = 0) (hb : am.rexB = 1)
    (part : Slice p (0x41 :: 0x8b :: am.modrm dst :: am.tail))
    (eq : am.addr (stage r k) (p + BitVec.ofNat 64 (movLoadLen am)) = x)
    (rd : Backed (r.state k).cpu.external x 4) :
    Changed r k root (p + num (movLoadLen am)) (gprNumber 0 0 dst)
      (num (ramReadU32 (r.state k).cpu.external x).toNat) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  rw [←eq] at rd ⊢
  have b := rd.busData
  obtain ⟨t,step,e⟩ := plain h (p + num (movLoadLen am))
    (mov_r32_m32_effect_step_data p 0x41 (by decide) dst am hv hx.symm hb.symm)
    (mov_r32_m32_effect_exact_data p 0x41 (by decide) dst am hv hx.symm hb.symm)
    ⟨h.pc,b.limit,b⟩ part rfl rfl
  refine Fetched.change step o (e.writes.trans (wordNum b)) ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by
    change _ ∉ [Component.reg (gprNumber 0 0 dst),.rip]; simp; exact ne) rfl

theorem cmpKind (o : Ordinary r) (h : Reached r k root p)
    (op : UInt8) (v : BitVec 8) (mode : modrmMod op = 3)
    (idx : modrmReg op = 7) (part : Slice p (0x83 :: op :: immBytes 8 v)) :
    Retained r k root (p+3) ∧
    flags (stage r (k+1)) = cmpSpec (lo (stage r k) (gprNumber 0 0 (modrmRm op))) (v.signExtend 32) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h (p+3)
    (cmp_r32_imm8_effect_step p op v mode idx)
    (cmp_r32_imm8_effect_exact p op v mode idx)
    h.pc part rfl rfl
  refine ⟨Fetched.keep step o (fun j => e.agrees.agree (.reg j) (by simp) rfl),?_⟩
  rw [(Fetched.result step o).next o]
  exact exactFlags e.flags

theorem peerGone (o : Ordinary r) (h : Reached r k root p)
    (am : AddrMode) (hv : am.Valid) (hx : am.rexX = 0) (hb : am.rexB = 1)
    (part : Slice p (0x41 :: 0x83 :: am.modrm 7 :: (am.tail ++ [0])))
    (eq : am.addr (stage r k) (p + BitVec.ofNat 64 (4+am.tail.length)) = x)
    (rd : Backed (r.state k).cpu.external x 4) :
    Retained r k root (p + num (4+am.tail.length)) ∧
    cc (stage r (k+1)) 4 = !(ramReadU32 (r.state k).cpu.external x != 0) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  rw [←eq] at rd ⊢
  have b := rd.busData
  obtain ⟨t,step,e⟩ := plain h (p + num (4+am.tail.length))
    (cmp_m32_imm8_rex_effect_step_data p 0x41 (by decide) am hv hx.symm hb.symm 0)
    (cmp_m32_imm8_rex_effect_exact_data p 0x41 (by decide) am hv hx.symm hb.symm 0)
    ⟨h.pc,b.limit,b⟩ part rfl rfl
  have z : flags t = cmpSpec (memLoad (stage r k).external
      (am.addr (stage r k) (p+num (4+am.tail.length))) 32) 0 := exactFlags e.flags
  refine ⟨Fetched.keep step o (fun j => e.agrees.agree (.reg j) (by simp) rfl),?_⟩
  rw [(Fetched.result step o).next o]
  change cc t 4 = _
  rw [cc,z,condHolds_4,cmpSpec_ZF]
  simp only [bne, Bool.not_not]
  rw [Bool.eq_iff_iff,beq_iff_eq,beq_iff_eq]
  constructor
  · intro zero
    apply UInt32.toNat_inj.mp
    exact (wordAt b).symm.trans (congrArg BitVec.toNat zero)
  · intro zero
    apply BitVec.eq_of_toNat_eq
    exact (wordAt b).trans (congrArg UInt32.toNat zero)

theorem readStride (o : Ordinary r) (h : Reached r k root p)
    (part : Slice p [0x4c,0x69,0xe8,0x18,0x10,0x00,0x00]) :
    Changed r k root (p+7) 13 (BitVec.ofInt 64 ((reg (stage r k) 0).toInt * ((0x1018#32).signExtend 64).toInt)) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h (p+7)
    (imul_r64_r64_imm32_effect_step p 0x4c (by decide) 0xe8 rfl 0x1018)
    (imul_r64_r64_imm32_effect_exact p 0x4c (by decide) 0xe8 rfl 0x1018)
    h.pc part rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 13,.flags,.rip]; simp; exact ne) rfl

theorem writeStride (o : Ordinary r) (h : Reached r k root p)
    (part : Slice p [0x4c,0x69,0xf0,0x18,0x10,0x00,0x00]) :
    Changed r k root (p+7) 14 (BitVec.ofInt 64 ((reg (stage r k) 0).toInt * ((0x1018#32).signExtend 64).toInt)) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h (p+7)
    (imul_r64_r64_imm32_effect_step p 0x4c (by decide) 0xf0 rfl 0x1018)
    (imul_r64_r64_imm32_effect_exact p 0x4c (by decide) 0xf0 rfl 0x1018)
    h.pc part rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 14,.flags,.rip]; simp; exact ne) rfl

theorem isEmpty0 (o : Ordinary r) (h : Reached r k root p)
    (part : Slice p [0x48,0x85,0xc0]) :
    Retained r k root (p+3) ∧
    cc (stage r (k+1)) 4 = decide (reg (stage r k) 0 = 0) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h (p+3)
    (test_r64_r64_effect_step p 0x48 0xc0 (by decide) rfl)
    (test_r64_r64_effect_exact p 0x48 0xc0 (by decide) rfl)
    h.pc part rfl rfl
  have z : (flags t).ZF = ((reg (stage r k) 0 &&& reg (stage r k) 0) == 0) := e.flags.2.2.2.1
  refine ⟨Fetched.keep step o (fun j => e.agrees.agree (.reg j) (by simp) rfl),?_⟩
  rw [(Fetched.result step o).next o]
  change cc t 4 = _
  rw [cc,condHolds_4,z,BitVec.and_self,Bool.eq_iff_iff,beq_iff_eq,decide_eq_true_eq]

theorem isEmpty1 (o : Ordinary r) (h : Reached r k root p)
    (part : Slice p [0x48,0x85,0xc9]) :
    Retained r k root (p+3) ∧
    cc (stage r (k+1)) 4 = decide (reg (stage r k) 1 = 0) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h (p+3)
    (test_r64_r64_effect_step p 0x48 0xc9 (by decide) rfl)
    (test_r64_r64_effect_exact p 0x48 0xc9 (by decide) rfl)
    h.pc part rfl rfl
  have z : (flags t).ZF = ((reg (stage r k) 1 &&& reg (stage r k) 1) == 0) := e.flags.2.2.2.1
  refine ⟨Fetched.keep step o (fun j => e.agrees.agree (.reg j) (by simp) rfl),?_⟩
  rw [(Fetched.result step o).next o]
  change cc t 4 = _
  rw [cc,condHolds_4,z,BitVec.and_self,Bool.eq_iff_iff,beq_iff_eq,decide_eq_true_eq]

end JobChannel.HTTPS.Agent.Low
