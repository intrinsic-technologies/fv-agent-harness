import Harness.Proofs.RamfsStringSites
import Harness.Proofs.RamfsResolveOps
import X86Proofs.Refine.Field
import X86Proofs.Instructions.Add.Generated.Imm32.Triple
import X86Proofs.Instructions.Add.Generated.Imm8.Triple
import X86Proofs.Instructions.Add.Generated.RM.Triple
import X86Proofs.Instructions.Add.Generated.RR.Triple
import X86Proofs.Instructions.And.Generated.Imm32.Triple
import X86Proofs.Instructions.And.Generated.RM.Triple
import X86Proofs.Instructions.And.Generated.RR.Triple
import X86Proofs.Instructions.Cmov.Generated.RR.Triple
import X86Proofs.Instructions.Cmp.Generated.AccImm32.Triple
import X86Proofs.Instructions.Cmp.Generated.Imm32.Triple
import X86Proofs.Instructions.Cmp.Generated.Imm8.Triple
import X86Proofs.Instructions.Cmp.Generated.M8Imm8.Triple
import X86Proofs.Instructions.Cmp.Generated.MImm8.Triple
import X86Proofs.Instructions.Cmp.Generated.MR.Triple
import X86Proofs.Instructions.Cmp.Generated.R8M8.Triple
import X86Proofs.Instructions.Cmp.Generated.RM.Triple
import X86Proofs.Instructions.Cmp.Generated.RR.Triple
import X86Proofs.Instructions.Imul.Generated.RRImm32.Triple
import X86Proofs.Instructions.Inc.Generated.R.Triple
import X86Proofs.Instructions.Lea.Triple
import X86Proofs.Instructions.Mov.Generated.M8R8.Triple
import X86Proofs.Instructions.Mov.Generated.MR.Triple
import X86Proofs.Instructions.Mov.Generated.R8Imm8.Triple
import X86Proofs.Instructions.Mov.Generated.RM.Triple
import X86Proofs.Instructions.Mov.Triple
import X86Proofs.Instructions.MovLoad.Triple
import X86Proofs.Instructions.MovStore.Triple
import X86Proofs.Instructions.Movzx.Generated.RM8.Triple
import X86Proofs.Instructions.NopMem.Triple
import X86Proofs.Instructions.Not.Generated.R.Triple
import X86Proofs.Instructions.Or.Generated.RR.Triple
import X86Proofs.Instructions.Setcc.Generated.R8.Triple
import X86Proofs.Instructions.Shr.Generated.R.Triple
import X86Proofs.Instructions.Sub.Generated.Imm8.Triple
import X86Proofs.Instructions.Sub.Generated.RR.Triple
import X86Proofs.Instructions.Test.Generated.R8.Triple
import X86Proofs.Instructions.Test.Generated.R8Imm8.Triple
import X86Proofs.Instructions.Test.Generated.RR.Triple
import X86Proofs.Instructions.Xor.Generated.RR.Triple

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 16384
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
namespace RamfsPath
open _root_.JobChannel.HTTPS.Agent.Low.Direct (Flow StackPart Protected)
open Channel
variable {r : KernelRun} {k l : Nat} {root ret sp p q a : Word} {P : Word → Prop}

namespace Code

def i203f1d : Site where
  pc := 0x203f1d
  step := fun s => s.set 0x203f21 4 ((s.g 4) - (0x38#64))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x203f21
      (sub_r64_imm8_effect_step 0x203f1d 0x48 0xec 0x38 (by decide) (by decide) (by decide))
      (sub_r64_imm8_effect_exact 0x203f1d 0x48 0xec 0x38 (by decide) (by decide) (by decide))
      h.pc b203f1d rfl rfl
    have z : Changed r k root 0x203f21 4 ((reg (stage r k) 4) - (0x38#64)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 4,.flags,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i203f21 : Site where
  pc := 0x203f21
  step := fun s => s.set 0x203f24 3 ((s.g 9))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x203f24
      (mov_r64_r64_effect_step 0x203f21 0x4c 0xcb (by decide) (by decide))
      (mov_r64_r64_effect_exact 0x203f21 0x4c 0xcb (by decide) (by decide))
      h.pc b203f21 rfl rfl
    have z : Changed r k root 0x203f24 3 ((reg (stage r k) 9)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 3,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i203f24 : Site where
  pc := 0x203f24
  step := fun s => s.set 0x203f27 14 ((s.g 8))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x203f27
      (mov_r64_r64_effect_step 0x203f24 0x4d 0xc6 (by decide) (by decide))
      (mov_r64_r64_effect_exact 0x203f24 0x4d 0xc6 (by decide) (by decide))
      h.pc b203f24 rfl rfl
    have z : Changed r k root 0x203f27 14 ((reg (stage r k) 8)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 14,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i203f27 : Site where
  pc := 0x203f27
  step := fun s => s.set 0x203f2a 15 ((s.g 1))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x203f2a
      (mov_r64_r64_effect_step 0x203f27 0x49 0xcf (by decide) (by decide))
      (mov_r64_r64_effect_exact 0x203f27 0x49 0xcf (by decide) (by decide))
      h.pc b203f27 rfl rfl
    have z : Changed r k root 0x203f2a 15 ((reg (stage r k) 1)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 15,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i203f2a : Site where
  pc := 0x203f2a
  step := fun s => s.set 0x203f2d 12 ((s.g 2))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x203f2d
      (mov_r64_r64_effect_step 0x203f2a 0x49 0xd4 (by decide) (by decide))
      (mov_r64_r64_effect_exact 0x203f2a 0x49 0xd4 (by decide) (by decide))
      h.pc b203f2a rfl rfl
    have z : Changed r k root 0x203f2d 12 ((reg (stage r k) 2)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 12,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i203f2d : Site where
  pc := 0x203f2d
  step := fun s => s.set 0x203f30 2 ((s.g 6))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x203f30
      (mov_r64_r64_effect_step 0x203f2d 0x48 0xf2 (by decide) (by decide))
      (mov_r64_r64_effect_exact 0x203f2d 0x48 0xf2 (by decide) (by decide))
      h.pc b203f2d rfl rfl
    have z : Changed r k root 0x203f30 2 ((reg (stage r k) 6)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i203f30 : Site where
  pc := 0x203f30
  step := fun s => s.set 0x203f35 1 (((0x100#32)).setWidth 64)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x203f35
      (mov_r32_imm32_effect_step 0x203f30 0xb9 (by unfold MovImmOpcode; decide) 0x100)
      (mov_r32_imm32_effect_exact 0x203f30 0xb9 (by unfold MovImmOpcode; decide) 0x100)
      h.pc b203f30 rfl rfl
    have z : Changed r k root 0x203f35 1 (((0x100#32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl)
    exact u.change z (rfl)

def i203f35 : Site where
  pc := 0x203f35
  step := fun s => s.write 0x203f39 (s.g 5 + 0xffffffffffffffb0) (s.g 7)
  guard := fun s P => WritableBytes s (s.g 5 + 0xffffffffffffffb0) 8 P
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 5 (.d8 0xb0)).addr (stage r k) 0x203f39 = s.g 5 + 0xffffffffffffffb0 := by
      change reg (stage r k) 5 + 0xffffffffffffffb0 = _
      exact (by rw [u.regs])
    have wr := u.writeOk g
    rw [←stage_ram,←addr] at wr
    obtain ⟨t,st⟩ := store h 0x203f39 (reg (stage r k) 7) wr
      (mov_m64_r64_effect_step_data 0x203f35 0x48 (by decide) 7 (.base 5 (.d8 0xb0)) (by decide) (by decide) (by decide))
      (mov_m64_r64_effect_exact_data 0x203f35 0x48 (by decide) 7 (.base 5 (.d8 0xb0)) (by decide) (by decide) (by decide))
      ⟨h.pc,wr.valid root⟩ b203f35 (by exact Lift.applyWrites_mem_external _ _ _) rfl
      (by intro j; simp [movM64R64Effect])
    rw [addr] at st
    exact u.store g o h.covered st (by rw [u.regs])

def i203f39 : Site where
  pc := 0x203f39
  step := fun s => s.set 0x203f3c 6 ((s.g 12))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x203f3c
      (mov_r64_r64_effect_step 0x203f39 0x4c 0xe6 (by decide) (by decide))
      (mov_r64_r64_effect_exact 0x203f39 0x4c 0xe6 (by decide) (by decide))
      h.pc b203f39 rfl rfl
    have z : Changed r k root 0x203f3c 6 ((reg (stage r k) 12)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i203f41 : Site where
  pc := 0x203f41
  step := fun s => (s.go 0x203f44).signal 8 (((s.g 0) &&& (s.g 0)).msb)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x203f44
      (test_r64_r64_effect_step 0x203f41 0x48 0xc0 (by decide) (by decide))
      (test_r64_r64_effect_exact 0x203f41 0x48 0xc0 (by decide) (by decide))
      h.pc b203f41 rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    have f : (flags t).SF = ((reg (stage r k) 0) &&& (reg (stage r k) 0)).msb := e.flags.2.2.2.2.1
    refine signal (u.keep z) ?_
    rw [cc,(Fetched.result edge o).next o]
    change (flags t).SF = _
    rw [f]
    exact (by rw [u.regs])

def i203f44 : Site where
  pc := 0x203f44
  step := fun s => s.go (if s.bit then 0x20423f else 0x203f4a)
  guard := fun s _ => s.test = 8
  sound := by
    intro r k root P s o h map u g
    exact u.keep (cond32 o h 8 0x2f5 s.bit (u.cond g (by decide)) b203f44 (by decide))

def i203f4a : Site where
  pc := 0x203f4a
  step := fun s => s.set 0x203f4f 0 (((memLoad s.ram (s.g 12 + 0x0) 8).setWidth 32).setWidth 64)
  guard := fun s _ => Readable s (s.g 12 + 0x0) 1
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.sib 12 none 0 .none).addr (stage r k) 0x203f4f = s.g 12 + 0x0 := by
      change reg (stage r k) 12 + 0x0 = _
      exact (by rw [u.regs])
    have rd := (u.backed g).busData
    rw [←addr] at rd
    obtain ⟨t,edge,e⟩ := plain h 0x203f4f
      (movzx_r32_m8_rex_effect_step_data 0x203f4a 0x41 (by decide) 0 (.sib 12 none 0 .none) (by decide) (by decide) (by decide))
      (movzx_r32_m8_rex_effect_exact_data 0x203f4a 0x41 (by decide) 0 (.sib 12 none 0 .none) (by decide) (by decide) (by decide))
      ⟨h.pc,rd.limit,rd⟩ b203f4a rfl rfl
    have z : Changed r k root 0x203f4f 0 (((memLoad (stage r k).external ((AddrMode.sib 12 none 0 .none).addr (stage r k) 0x203f4f) 8).setWidth 32).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [Backed.load (n := 8) rd,stage_ram,addr,u.load 8 g])

def i203f4f : Site where
  pc := 0x203f4f
  step := fun s => (s.go 0x203f51).signal 4 (((((s.g 0).setWidth 32) &&& ((s.g 0).setWidth 32)) == 0))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x203f51
      (test_r32_r32_effect_step 0x203f4f 0xc0 (by decide))
      (test_r32_r32_effect_exact 0x203f4f 0xc0 (by decide))
      h.pc b203f4f rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    have f : (flags t).ZF = ((((reg (stage r k) 0).setWidth 32) &&& ((reg (stage r k) 0).setWidth 32)) == 0) := e.flags.2.2.2.1
    refine signal (u.keep z) ?_
    rw [cc,(Fetched.result edge o).next o]
    change (flags t).ZF = _
    rw [f]
    exact (by rw [u.regs])

def i203f51 : Site where
  pc := 0x203f51
  step := fun s => s.go (if s.bit then 0x204238 else 0x203f57)
  guard := fun s _ => s.test = 4
  sound := by
    intro r k root P s o h map u g
    exact u.keep (cond32 o h 4 0x2e1 s.bit (u.cond g (by decide)) b203f51 (by decide))

def i203f57 : Site where
  pc := 0x203f57
  step := fun s => s.set 0x203f5a 8 ((((s.g 8).setWidth 32) ^^^ ((s.g 8).setWidth 32)).setWidth 64)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x203f5a
      (xor_r32_r32_rex_effect_step 0x203f57 0x45 0xc0 (by decide) (by decide))
      (xor_r32_r32_rex_effect_exact 0x203f57 0x45 0xc0 (by decide) (by decide))
      h.pc b203f57 rfl rfl
    have z : Changed r k root 0x203f5a 8 ((((reg (stage r k) 8).setWidth 32) ^^^ ((reg (stage r k) 8).setWidth 32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 8,.flags,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i203f5a : Site where
  pc := 0x203f5a
  step := fun s => (s.go 0x203f5d).signal 4 (condHolds 4 (cmpSpec ((s.g 0).setWidth 32) (0x2f#32)))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x203f5d
      (cmp_r32_imm8_effect_step 0x203f5a 0xf8 0x2f (by decide) (by decide))
      (cmp_r32_imm8_effect_exact 0x203f5a 0xf8 0x2f (by decide) (by decide))
      h.pc b203f5a rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    have f : flags t = cmpSpec ((reg (stage r k) 0).setWidth 32) (0x2f#32) := exactFlags e.flags
    refine signal (u.keep z) ?_
    rw [cc,(Fetched.result edge o).next o]
    change condHolds 4 (flags t) = _
    rw [f]
    exact (by rw [u.regs])

def i203f5d : Site where
  pc := 0x203f5d
  step := fun s => s.go (if s.bit then 0x203f6a else 0x203f5f)
  guard := fun s _ => s.test = 4
  sound := by
    intro r k root P s o h map u g
    exact u.keep (cond8 o h 4 0xb s.bit (u.cond g (by decide)) b203f5d (by decide))

def i203f5f : Site where
  pc := 0x203f5f
  step := fun s => s.set 0x203f63 0 ((memLoad s.ram (s.g 5 + 0xffffffffffffffb0) 64))
  guard := fun s _ => Readable s (s.g 5 + 0xffffffffffffffb0) 8
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 5 (.d8 0xb0)).addr (stage r k) 0x203f63 = s.g 5 + 0xffffffffffffffb0 := by
      change reg (stage r k) 5 + 0xffffffffffffffb0 = _
      exact (by rw [u.regs])
    have rd := (u.backed g).busData
    rw [←addr] at rd
    obtain ⟨t,edge,e⟩ := plain h 0x203f63
      (mov_r64_m64_effect_step_data 0x203f5f 0x48 (by decide) 0 (.base 5 (.d8 0xb0)) (by decide) (by decide) (by decide))
      (mov_r64_m64_effect_exact_data 0x203f5f 0x48 (by decide) 0 (.base 5 (.d8 0xb0)) (by decide) (by decide) (by decide))
      ⟨h.pc,rd.limit,rd⟩ b203f5f rfl rfl
    have z : Changed r k root 0x203f63 0 ((memLoad (stage r k).external ((AddrMode.base 5 (.d8 0xb0)).addr (stage r k) 0x203f63) 64)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [Backed.load (n := 64) rd,stage_ram,addr,u.load 64 g])

def i203f63 : Site where
  pc := 0x203f63
  step := fun s => s.set 0x203f6a 8 (((memLoad s.ram (s.g 0 + 0x2d4) 32)).setWidth 64)
  guard := fun s _ => Readable s (s.g 0 + 0x2d4) 4
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 0 (.d32 0x2d4)).addr (stage r k) 0x203f6a = s.g 0 + 0x2d4 := by
      change reg (stage r k) 0 + 0x2d4 = _
      exact (by rw [u.regs])
    have rd := (u.backed g).busData
    rw [←addr] at rd
    obtain ⟨t,edge,e⟩ := plain h 0x203f6a
      (mov_r32_m32_effect_step_data 0x203f63 0x44 (by decide) 0 (.base 0 (.d32 0x2d4)) (by decide) (by decide) (by decide))
      (mov_r32_m32_effect_exact_data 0x203f63 0x44 (by decide) 0 (.base 0 (.d32 0x2d4)) (by decide) (by decide) (by decide))
      ⟨h.pc,rd.limit,rd⟩ b203f63 rfl rfl
    have z : Changed r k root 0x203f6a 8 (((memLoad (stage r k).external ((AddrMode.base 0 (.d32 0x2d4)).addr (stage r k) 0x203f6a) 32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 8,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [Backed.load (n := 32) rd,stage_ram,addr,u.load 32 g])

def i203f6a : Site where
  pc := 0x203f6a
  step := fun s => s.write 0x203f6d (s.g 3 + 0x0) (0x0#8)
  guard := fun s P => WritableBytes s (s.g 3 + 0x0) 1 P
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 3 .none).addr (stage r k) 0x203f6d = s.g 3 + 0x0 := by
      change reg (stage r k) 3 + 0x0 = _
      exact (by rw [u.regs])
    have wr := u.writeOk g
    rw [←stage_ram,←addr] at wr
    obtain ⟨t,st⟩ := store h 0x203f6d (0x0#8) wr
      (mov_m8_imm8_effect_step_data 0x203f6a (.base 3 .none) (by decide) (by decide) (by decide) 0x0)
      (mov_m8_imm8_effect_exact_data 0x203f6a (.base 3 .none) (by decide) (by decide) (by decide) 0x0)
      ⟨h.pc,wr.valid root⟩ b203f6a (by exact Lift.applyWrites_mem_external _ _ _) rfl
      (by intro j; simp [movM8Imm8Effect])
    rw [addr] at st
    exact u.store g o h.covered st (rfl)

def i203f6d : Site where
  pc := 0x203f6d
  step := fun s => s.set 0x203f70 13 ((((s.g 13).setWidth 32) ^^^ ((s.g 13).setWidth 32)).setWidth 64)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x203f70
      (xor_r32_r32_rex_effect_step 0x203f6d 0x45 0xed (by decide) (by decide))
      (xor_r32_r32_rex_effect_exact 0x203f6d 0x45 0xed (by decide) (by decide))
      h.pc b203f6d rfl rfl
    have z : Changed r k root 0x203f70 13 ((((reg (stage r k) 13).setWidth 32) ^^^ ((reg (stage r k) 13).setWidth 32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 13,.flags,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i203f70 : Site where
  pc := 0x203f70
  step := fun s => s.write 0x203f74 (s.g 5 + 0xffffffffffffffc0) (s.g 14)
  guard := fun s P => WritableBytes s (s.g 5 + 0xffffffffffffffc0) 8 P
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 5 (.d8 0xc0)).addr (stage r k) 0x203f74 = s.g 5 + 0xffffffffffffffc0 := by
      change reg (stage r k) 5 + 0xffffffffffffffc0 = _
      exact (by rw [u.regs])
    have wr := u.writeOk g
    rw [←stage_ram,←addr] at wr
    obtain ⟨t,st⟩ := store h 0x203f74 (reg (stage r k) 14) wr
      (mov_m64_r64_effect_step_data 0x203f70 0x4c (by decide) 6 (.base 5 (.d8 0xc0)) (by decide) (by decide) (by decide))
      (mov_m64_r64_effect_exact_data 0x203f70 0x4c (by decide) 6 (.base 5 (.d8 0xc0)) (by decide) (by decide) (by decide))
      ⟨h.pc,wr.valid root⟩ b203f70 (by exact Lift.applyWrites_mem_external _ _ _) rfl
      (by intro j; simp [movM64R64Effect])
    rw [addr] at st
    exact u.store g o h.covered st (by rw [u.regs])

def i203f74 : Site where
  pc := 0x203f74
  step := fun s => s.write 0x203f78 (s.g 5 + 0xffffffffffffffc8) (s.g 15)
  guard := fun s P => WritableBytes s (s.g 5 + 0xffffffffffffffc8) 8 P
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 5 (.d8 0xc8)).addr (stage r k) 0x203f78 = s.g 5 + 0xffffffffffffffc8 := by
      change reg (stage r k) 5 + 0xffffffffffffffc8 = _
      exact (by rw [u.regs])
    have wr := u.writeOk g
    rw [←stage_ram,←addr] at wr
    obtain ⟨t,st⟩ := store h 0x203f78 (reg (stage r k) 15) wr
      (mov_m64_r64_effect_step_data 0x203f74 0x4c (by decide) 7 (.base 5 (.d8 0xc8)) (by decide) (by decide) (by decide))
      (mov_m64_r64_effect_exact_data 0x203f74 0x4c (by decide) 7 (.base 5 (.d8 0xc8)) (by decide) (by decide) (by decide))
      ⟨h.pc,wr.valid root⟩ b203f74 (by exact Lift.applyWrites_mem_external _ _ _) rfl
      (by intro j; simp [movM64R64Effect])
    rw [addr] at st
    exact u.store g o h.covered st (by rw [u.regs])

def i203f78 : Site where
  pc := 0x203f78
  step := fun s => s.write 0x203f7c (s.g 5 + 0xffffffffffffffa8) (s.g 3)
  guard := fun s P => WritableBytes s (s.g 5 + 0xffffffffffffffa8) 8 P
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 5 (.d8 0xa8)).addr (stage r k) 0x203f7c = s.g 5 + 0xffffffffffffffa8 := by
      change reg (stage r k) 5 + 0xffffffffffffffa8 = _
      exact (by rw [u.regs])
    have wr := u.writeOk g
    rw [←stage_ram,←addr] at wr
    obtain ⟨t,st⟩ := store h 0x203f7c (reg (stage r k) 3) wr
      (mov_m64_r64_effect_step_data 0x203f78 0x48 (by decide) 3 (.base 5 (.d8 0xa8)) (by decide) (by decide) (by decide))
      (mov_m64_r64_effect_exact_data 0x203f78 0x48 (by decide) 3 (.base 5 (.d8 0xa8)) (by decide) (by decide) (by decide))
      ⟨h.pc,wr.valid root⟩ b203f78 (by exact Lift.applyWrites_mem_external _ _ _) rfl
      (by intro j; simp [movM64R64Effect])
    rw [addr] at st
    exact u.store g o h.covered st (by rw [u.regs])

def i203f7c : Site where
  pc := 0x203f7c
  step := fun s => s.go 0x203f99
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    exact u.keep (jump8 o h 0x1b b203f7c (by decide))

def i203f80 : Site where
  pc := 0x203f80
  step := fun s => s.set 0x203f87 0 ((0xffffffffffffffea#64))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x203f87
      (mov_r64_imm32_effect_step 0x203f80 0x48 0xc0 (by decide) (by decide) (by decide) 0xffffffea)
      (mov_r64_imm32_effect_exact 0x203f80 0x48 0xc0 (by decide) (by decide) (by decide) 0xffffffea)
      h.pc b203f80 rfl rfl
    have z : Changed r k root 0x203f87 0 ((0xffffffffffffffea#64)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl)
    exact u.change z (rfl)

def i203f87 : Site where
  pc := 0x203f87
  step := fun s => s.set 0x203f8d 10 (((0x1#32)).setWidth 64)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x203f8d
      (mov_r32_imm32_rex_effect_step 0x203f87 0x41 0xba (by decide) (by unfold MovImmOpcode; decide) 0x1)
      (mov_r32_imm32_rex_effect_exact 0x203f87 0x41 0xba (by decide) (by unfold MovImmOpcode; decide) 0x1)
      h.pc b203f87 rfl rfl
    have z : Changed r k root 0x203f8d 10 (((0x1#32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 10,.rip]; simp; exact ne) rfl)
    exact u.change z (rfl)

def i203f8d : Site where
  pc := 0x203f8d
  step := fun s => s.set 0x203f90 9 ((s.g 0))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x203f90
      (mov_r64_r64_effect_step 0x203f8d 0x49 0xc1 (by decide) (by decide))
      (mov_r64_r64_effect_exact 0x203f8d 0x49 0xc1 (by decide) (by decide))
      h.pc b203f8d rfl rfl
    have z : Changed r k root 0x203f90 9 ((reg (stage r k) 0)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 9,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i203f90 : Site where
  pc := 0x203f90
  step := fun s => (s.go 0x203f93).signal 4 (((((s.g 10).setWidth 32) &&& ((s.g 10).setWidth 32)) == 0))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x203f93
      (test_r32_r32_rex_effect_step 0x203f90 0x45 0xd2 (by decide) (by decide))
      (test_r32_r32_rex_effect_exact 0x203f90 0x45 0xd2 (by decide) (by decide))
      h.pc b203f90 rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    have f : (flags t).ZF = ((((reg (stage r k) 10).setWidth 32) &&& ((reg (stage r k) 10).setWidth 32)) == 0) := e.flags.2.2.2.1
    refine signal (u.keep z) ?_
    rw [cc,(Fetched.result edge o).next o]
    change (flags t).ZF = _
    rw [f]
    exact (by rw [u.regs])

def i203f93 : Site where
  pc := 0x203f93
  step := fun s => s.go (if (!s.bit) then 0x20423f else 0x203f99)
  guard := fun s _ => s.test = 4
  sound := by
    intro r k root P s o h map u g
    exact u.keep (cond32 o h 5 0x2a6 (!s.bit) (u.ne g) b203f93 (by decide))

def i203f99 : Site where
  pc := 0x203f99
  step := fun s => (s.go 0x203fa0).signal 7 (condHolds 7 (cmpSpec ((s.g 13).setWidth 32) (0xff#32)))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x203fa0
      (cmp_r32_imm32_rex_effect_step 0x203f99 0x41 0xfd 0xff (by decide) (by decide) (by decide))
      (cmp_r32_imm32_rex_effect_exact 0x203f99 0x41 0xfd 0xff (by decide) (by decide) (by decide))
      h.pc b203f99 rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    have f : flags t = cmpSpec ((reg (stage r k) 13).setWidth 32) (0xff#32) := exactFlags e.flags
    refine signal (u.keep z) ?_
    rw [cc,(Fetched.result edge o).next o]
    change condHolds 7 (flags t) = _
    rw [f]
    exact (by rw [u.regs])

def i203fa0 : Site where
  pc := 0x203fa0
  step := fun s => s.go (if s.bit then 0x20421b else 0x203fa6)
  guard := fun s _ => s.test = 7
  sound := by
    intro r k root P s o h map u g
    exact u.keep (cond32 o h 7 0x275 s.bit (u.cond g (by decide)) b203fa0 (by decide))

def i203fa6 : Site where
  pc := 0x203fa6
  step := fun s => s.set 0x203fa9 1 ((((s.g 13).setWidth 32)).setWidth 64)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x203fa9
      (mov_r32_r32_rex_effect_step 0x203fa6 0x44 0xe9 (by decide) (by decide))
      (mov_r32_r32_rex_effect_exact 0x203fa6 0x44 0xe9 (by decide) (by decide))
      h.pc b203fa6 rfl rfl
    have z : Changed r k root 0x203fa9 1 ((((reg (stage r k) 13).setWidth 32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i203fa9 : Site where
  pc := 0x203fa9
  step := fun s => s.go 0x203fb0
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x203fb0
      (nop_m_effect_step 0x203fa9 [] (by simp [NopPrefix] <;> decide) (by decide) (.base 0 (.d32 0x0)) (by decide) (by decide) (by decide))
      (nop_m_effect_exact 0x203fa9 [] (by simp [NopPrefix] <;> decide) (by decide) (.base 0 (.d32 0x0)) (by decide) (by decide) (by decide))
      h.pc b203fa9 rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    exact u.keep z

def i203fb0 : Site where
  pc := 0x203fb0
  step := fun s => (s.go 0x203fb5).signal 4 (condHolds 4 (cmpSpec (memLoad s.ram (s.g 12 + (s.g 1 <<< 0) + 0x0) 8) (0x2f#8)))
  guard := fun s _ => Readable s (s.g 12 + (s.g 1 <<< 0) + 0x0) 1
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.sib 12 (some 1) 0 .none).addr (stage r k) 0x203fb5 = s.g 12 + (s.g 1 <<< 0) + 0x0 := by
      change reg (stage r k) 12 + (reg (stage r k) 1 <<< 0) + 0x0 = _
      exact (by rw [u.regs,u.regs])
    have rd := (u.backed g).busData
    rw [←addr] at rd
    obtain ⟨t,edge,e⟩ := plain h 0x203fb5
      (cmp_m8_imm8_rex_effect_step_data 0x203fb0 0x41 (by decide) (.sib 12 (some 1) 0 .none) (by decide) (by decide) (by decide) 0x2f)
      (cmp_m8_imm8_rex_effect_exact_data 0x203fb0 0x41 (by decide) (.sib 12 (some 1) 0 .none) (by decide) (by decide) (by decide) 0x2f)
      ⟨h.pc,rd.limit,rd⟩ b203fb0 rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    have f : flags t = cmpSpec (memLoad (stage r k).external ((AddrMode.sib 12 (some 1) 0 .none).addr (stage r k) 0x203fb5) 8) (0x2f#8) := exactFlags e.flags
    refine signal (u.keep z) ?_
    rw [cc,(Fetched.result edge o).next o]
    change condHolds 4 (flags t) = _
    rw [f]
    exact (by rw [Backed.load (n := 8) rd,stage_ram,addr,u.load 8 g])

def i203fb5 : Site where
  pc := 0x203fb5
  step := fun s => s.go (if (!s.bit) then 0x203fc8 else 0x203fb7)
  guard := fun s _ => s.test = 4
  sound := by
    intro r k root P s o h map u g
    exact u.keep (cond8 o h 5 0x11 (!s.bit) (u.ne g) b203fb5 (by decide))

def i203fb7 : Site where
  pc := 0x203fb7
  step := fun s => s.set 0x203fba 1 ((s.g 1) + 1)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x203fba
      (inc_r64_effect_step 0x203fb7 0x48 0xc1 (by decide) (by decide) (by decide))
      (inc_r64_effect_exact 0x203fb7 0x48 0xc1 (by decide) (by decide) (by decide))
      h.pc b203fb7 rfl rfl
    have z : Changed r k root 0x203fba 1 ((reg (stage r k) 1) + 1) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 1,.flags,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i203fba : Site where
  pc := 0x203fba
  step := fun s => (s.go 0x203fc1).signal 4 (condHolds 4 (cmpSpec (s.g 1) (0x100#64)))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x203fc1
      (cmp_r64_imm32_effect_step 0x203fba 0x48 0xf9 0x100 (by decide) (by decide) (by decide))
      (cmp_r64_imm32_effect_exact 0x203fba 0x48 0xf9 0x100 (by decide) (by decide) (by decide))
      h.pc b203fba rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    have f : flags t = cmpSpec (reg (stage r k) 1) (0x100#64) := exactFlags e.flags
    refine signal (u.keep z) ?_
    rw [cc,(Fetched.result edge o).next o]
    change condHolds 4 (flags t) = _
    rw [f]
    exact (by rw [u.regs])

def i203fc1 : Site where
  pc := 0x203fc1
  step := fun s => s.go (if (!s.bit) then 0x203fb0 else 0x203fc3)
  guard := fun s _ => s.test = 4
  sound := by
    intro r k root P s o h map u g
    exact u.keep (cond8 o h 5 0xed (!s.bit) (u.ne g) b203fc1 (by decide))

def i203fc8 : Site where
  pc := 0x203fc8
  step := fun s => (s.go 0x203fce).signal 7 (condHolds 7 (cmpSpec ((s.g 1).setWidth 32) (0xff#32)))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x203fce
      (cmp_r32_imm32_effect_step 0x203fc8 0xf9 0xff (by decide) (by decide))
      (cmp_r32_imm32_effect_exact 0x203fc8 0xf9 0xff (by decide) (by decide))
      h.pc b203fc8 rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    have f : flags t = cmpSpec ((reg (stage r k) 1).setWidth 32) (0xff#32) := exactFlags e.flags
    refine signal (u.keep z) ?_
    rw [cc,(Fetched.result edge o).next o]
    change condHolds 7 (flags t) = _
    rw [f]
    exact (by rw [u.regs])

def i203fce : Site where
  pc := 0x203fce
  step := fun s => s.go (if s.bit then 0x20421b else 0x203fd4)
  guard := fun s _ => s.test = 7
  sound := by
    intro r k root P s o h map u g
    exact u.keep (cond32 o h 7 0x247 s.bit (u.cond g (by decide)) b203fce (by decide))

def i203fd4 : Site where
  pc := 0x203fd4
  step := fun s => s.set 0x203fd7 13 ((((s.g 1).setWidth 32)).setWidth 64)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x203fd7
      (mov_r32_r32_rex_effect_step 0x203fd4 0x41 0xcd (by decide) (by decide))
      (mov_r32_r32_rex_effect_exact 0x203fd4 0x41 0xcd (by decide) (by decide))
      h.pc b203fd4 rfl rfl
    have z : Changed r k root 0x203fd7 13 ((((reg (stage r k) 1).setWidth 32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 13,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i203fd7 : Site where
  pc := 0x203fd7
  step := fun s => (s.go 0x203fdc).signal 4 (condHolds 4 (cmpSpec (memLoad s.ram (s.g 12 + (s.g 13 <<< 0) + 0x0) 8) (0x0#8)))
  guard := fun s _ => Readable s (s.g 12 + (s.g 13 <<< 0) + 0x0) 1
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.sib 12 (some 13) 0 .none).addr (stage r k) 0x203fdc = s.g 12 + (s.g 13 <<< 0) + 0x0 := by
      change reg (stage r k) 12 + (reg (stage r k) 13 <<< 0) + 0x0 = _
      exact (by rw [u.regs,u.regs])
    have rd := (u.backed g).busData
    rw [←addr] at rd
    obtain ⟨t,edge,e⟩ := plain h 0x203fdc
      (cmp_m8_imm8_rex_effect_step_data 0x203fd7 0x43 (by decide) (.sib 12 (some 13) 0 .none) (by decide) (by decide) (by decide) 0x0)
      (cmp_m8_imm8_rex_effect_exact_data 0x203fd7 0x43 (by decide) (.sib 12 (some 13) 0 .none) (by decide) (by decide) (by decide) 0x0)
      ⟨h.pc,rd.limit,rd⟩ b203fd7 rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    have f : flags t = cmpSpec (memLoad (stage r k).external ((AddrMode.sib 12 (some 13) 0 .none).addr (stage r k) 0x203fdc) 8) (0x0#8) := exactFlags e.flags
    refine signal (u.keep z) ?_
    rw [cc,(Fetched.result edge o).next o]
    change condHolds 4 (flags t) = _
    rw [f]
    exact (by rw [Backed.load (n := 8) rd,stage_ram,addr,u.load 8 g])

def i203fdc : Site where
  pc := 0x203fdc
  step := fun s => s.go (if s.bit then 0x20421b else 0x203fe2)
  guard := fun s _ => s.test = 4
  sound := by
    intro r k root P s o h map u g
    exact u.keep (cond32 o h 4 0x239 s.bit (u.cond g (by decide)) b203fdc (by decide))

def i203fe2 : Site where
  pc := 0x203fe2
  step := fun s => s.set 0x203fe7 0 (((0x100#32)).setWidth 64)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x203fe7
      (mov_r32_imm32_effect_step 0x203fe2 0xb8 (by unfold MovImmOpcode; decide) 0x100)
      (mov_r32_imm32_effect_exact 0x203fe2 0xb8 (by unfold MovImmOpcode; decide) 0x100)
      h.pc b203fe2 rfl rfl
    have z : Changed r k root 0x203fe7 0 (((0x100#32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl)
    exact u.change z (rfl)

def i203fe7 : Site where
  pc := 0x203fe7
  step := fun s => s.set 0x203fe9 0 ((((s.g 0).setWidth 32) - ((s.g 1).setWidth 32)).setWidth 64)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x203fe9
      (sub_r32_r32_effect_step 0x203fe7 0xc8 (by decide))
      (sub_r32_r32_effect_exact 0x203fe7 0xc8 (by decide))
      h.pc b203fe7 rfl rfl
    have z : Changed r k root 0x203fe9 0 ((((reg (stage r k) 0).setWidth 32) - ((reg (stage r k) 1).setWidth 32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs,u.regs])

def i203fe9 : Site where
  pc := 0x203fe9
  step := fun s => s.set 0x203feb 1 ((((s.g 1).setWidth 32) ^^^ ((s.g 1).setWidth 32)).setWidth 64)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x203feb
      (xor_r32_r32_effect_step 0x203fe9 0xc9 (by decide))
      (xor_r32_r32_effect_exact 0x203fe9 0xc9 (by decide))
      h.pc b203fe9 rfl rfl
    have z : Changed r k root 0x203feb 1 ((((reg (stage r k) 1).setWidth 32) ^^^ ((reg (stage r k) 1).setWidth 32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 1,.flags,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i203feb : Site where
  pc := 0x203feb
  step := fun s => s.go 0x203ff0
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x203ff0
      (nop_m_effect_step 0x203feb [] (by simp [NopPrefix] <;> decide) (by decide) (.sib 0 (some 0) 0 (.d8 0x0)) (by decide) (by decide) (by decide))
      (nop_m_effect_exact 0x203feb [] (by simp [NopPrefix] <;> decide) (by decide) (.sib 0 (some 0) 0 (.d8 0x0)) (by decide) (by decide) (by decide))
      h.pc b203feb rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    exact u.keep z

def i203ff0 : Site where
  pc := 0x203ff0
  step := fun s => s.set 0x203ff5 2 (((memLoad s.ram (s.g 12 + (s.g 13 <<< 0) + 0x0) 8).setWidth 32).setWidth 64)
  guard := fun s _ => Readable s (s.g 12 + (s.g 13 <<< 0) + 0x0) 1
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.sib 12 (some 13) 0 .none).addr (stage r k) 0x203ff5 = s.g 12 + (s.g 13 <<< 0) + 0x0 := by
      change reg (stage r k) 12 + (reg (stage r k) 13 <<< 0) + 0x0 = _
      exact (by rw [u.regs,u.regs])
    have rd := (u.backed g).busData
    rw [←addr] at rd
    obtain ⟨t,edge,e⟩ := plain h 0x203ff5
      (movzx_r32_m8_rex_effect_step_data 0x203ff0 0x43 (by decide) 2 (.sib 12 (some 13) 0 .none) (by decide) (by decide) (by decide))
      (movzx_r32_m8_rex_effect_exact_data 0x203ff0 0x43 (by decide) 2 (.sib 12 (some 13) 0 .none) (by decide) (by decide) (by decide))
      ⟨h.pc,rd.limit,rd⟩ b203ff0 rfl rfl
    have z : Changed r k root 0x203ff5 2 (((memLoad (stage r k).external ((AddrMode.sib 12 (some 13) 0 .none).addr (stage r k) 0x203ff5) 8).setWidth 32).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [Backed.load (n := 8) rd,stage_ram,addr,u.load 8 g])

def i203ff5 : Site where
  pc := 0x203ff5
  step := fun s => (s.go 0x203ff7).signal 4 (((((s.g 2).setWidth 32) &&& ((s.g 2).setWidth 32)) == 0))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x203ff7
      (test_r32_r32_effect_step 0x203ff5 0xd2 (by decide))
      (test_r32_r32_effect_exact 0x203ff5 0xd2 (by decide))
      h.pc b203ff5 rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    have f : (flags t).ZF = ((((reg (stage r k) 2).setWidth 32) &&& ((reg (stage r k) 2).setWidth 32)) == 0) := e.flags.2.2.2.1
    refine signal (u.keep z) ?_
    rw [cc,(Fetched.result edge o).next o]
    change (flags t).ZF = _
    rw [f]
    exact (by rw [u.regs])

def i203ff7 : Site where
  pc := 0x203ff7
  step := fun s => s.go (if s.bit then 0x204030 else 0x203ff9)
  guard := fun s _ => s.test = 4
  sound := by
    intro r k root P s o h map u g
    exact u.keep (cond8 o h 4 0x37 s.bit (u.cond g (by decide)) b203ff7 (by decide))

def i203ff9 : Site where
  pc := 0x203ff9
  step := fun s => (s.go 0x203ffc).signal 4 (condHolds 4 (cmpSpec ((s.g 2).setWidth 32) (0x2f#32)))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x203ffc
      (cmp_r32_imm8_effect_step 0x203ff9 0xfa 0x2f (by decide) (by decide))
      (cmp_r32_imm8_effect_exact 0x203ff9 0xfa 0x2f (by decide) (by decide))
      h.pc b203ff9 rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    have f : flags t = cmpSpec ((reg (stage r k) 2).setWidth 32) (0x2f#32) := exactFlags e.flags
    refine signal (u.keep z) ?_
    rw [cc,(Fetched.result edge o).next o]
    change condHolds 4 (flags t) = _
    rw [f]
    exact (by rw [u.regs])

def i203ffc : Site where
  pc := 0x203ffc
  step := fun s => s.go (if s.bit then 0x204030 else 0x203ffe)
  guard := fun s _ => s.test = 4
  sound := by
    intro r k root P s o h map u g
    exact u.keep (cond8 o h 4 0x32 s.bit (u.cond g (by decide)) b203ffc (by decide))

def i203ffe : Site where
  pc := 0x203ffe
  step := fun s => (s.go 0x204002).signal 4 (condHolds 4 (cmpSpec (s.g 1) (0x3c#64)))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204002
      (cmp_r64_imm8_effect_step 0x203ffe 0x48 0xf9 0x3c (by decide) (by decide) (by decide))
      (cmp_r64_imm8_effect_exact 0x203ffe 0x48 0xf9 0x3c (by decide) (by decide) (by decide))
      h.pc b203ffe rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    have f : flags t = cmpSpec (reg (stage r k) 1) (0x3c#64) := exactFlags e.flags
    refine signal (u.keep z) ?_
    rw [cc,(Fetched.result edge o).next o]
    change condHolds 4 (flags t) = _
    rw [f]
    exact (by rw [u.regs])

def i204002 : Site where
  pc := 0x204002
  step := fun s => s.go (if s.bit then 0x203f80 else 0x204008)
  guard := fun s _ => s.test = 4
  sound := by
    intro r k root P s o h map u g
    exact u.keep (cond32 o h 4 0xffffff78 s.bit (u.cond g (by decide)) b204002 (by decide))

def i204008 : Site where
  pc := 0x204008
  step := fun s => s.set 0x20400b 13 ((s.g 13) + 1)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x20400b
      (inc_r64_effect_step 0x204008 0x49 0xc5 (by decide) (by decide) (by decide))
      (inc_r64_effect_exact 0x204008 0x49 0xc5 (by decide) (by decide) (by decide))
      h.pc b204008 rfl rfl
    have z : Changed r k root 0x20400b 13 ((reg (stage r k) 13) + 1) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 13,.flags,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i20400b : Site where
  pc := 0x20400b
  step := fun s => s.write 0x20400e (s.g 3 + (s.g 1 <<< 0) + 0x0) ((s.g 2).setWidth 8)
  guard := fun s P => WritableBytes s (s.g 3 + (s.g 1 <<< 0) + 0x0) 1 P
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.sib 3 (some 1) 0 .none).addr (stage r k) 0x20400e = s.g 3 + (s.g 1 <<< 0) + 0x0 := by
      change reg (stage r k) 3 + (reg (stage r k) 1 <<< 0) + 0x0 = _
      exact (by rw [u.regs,u.regs])
    have wr := u.writeOk g
    rw [←stage_ram,←addr] at wr
    obtain ⟨t,st⟩ := store h 0x20400e ((reg (stage r k) 2).setWidth 8) wr
      (mov_m8_r8_effect_step_data 0x20400b 2 (by decide) (.sib 3 (some 1) 0 .none) (by decide) (by decide) (by decide))
      (mov_m8_r8_effect_exact_data 0x20400b 2 (by decide) (.sib 3 (some 1) 0 .none) (by decide) (by decide) (by decide))
      ⟨h.pc,wr.valid root⟩ b20400b (by exact Lift.applyWrites_mem_external _ _ _) rfl
      (by intro j; simp [movM8R8Effect])
    rw [addr] at st
    exact u.store g o h.covered st (by rw [u.regs])

def i20400e : Site where
  pc := 0x20400e
  step := fun s => s.set 0x204011 1 ((s.g 1) + 1)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204011
      (inc_r64_effect_step 0x20400e 0x48 0xc1 (by decide) (by decide) (by decide))
      (inc_r64_effect_exact 0x20400e 0x48 0xc1 (by decide) (by decide) (by decide))
      h.pc b20400e rfl rfl
    have z : Changed r k root 0x204011 1 ((reg (stage r k) 1) + 1) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 1,.flags,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i204011 : Site where
  pc := 0x204011
  step := fun s => (s.go 0x204018).signal 4 (condHolds 4 (cmpSpec (s.g 13) (0x100#64)))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204018
      (cmp_r64_imm32_effect_step 0x204011 0x49 0xfd 0x100 (by decide) (by decide) (by decide))
      (cmp_r64_imm32_effect_exact 0x204011 0x49 0xfd 0x100 (by decide) (by decide) (by decide))
      h.pc b204011 rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    have f : flags t = cmpSpec (reg (stage r k) 13) (0x100#64) := exactFlags e.flags
    refine signal (u.keep z) ?_
    rw [cc,(Fetched.result edge o).next o]
    change condHolds 4 (flags t) = _
    rw [f]
    exact (by rw [u.regs])

def i204018 : Site where
  pc := 0x204018
  step := fun s => s.go (if (!s.bit) then 0x203ff0 else 0x20401a)
  guard := fun s _ => s.test = 4
  sound := by
    intro r k root P s o h map u g
    exact u.keep (cond8 o h 5 0xd6 (!s.bit) (u.ne g) b204018 (by decide))

def i204030 : Site where
  pc := 0x204030
  step := fun s => s.set 0x204032 0 ((((s.g 1).setWidth 32)).setWidth 64)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204032
      (mov_r32_r32_effect_step 0x204030 0xc8 (by decide))
      (mov_r32_r32_effect_exact 0x204030 0xc8 (by decide))
      h.pc b204030 rfl rfl
    have z : Changed r k root 0x204032 0 ((((reg (stage r k) 1).setWidth 32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i204032 : Site where
  pc := 0x204032
  step := fun s => s.set 0x204034 0 ((((s.g 0).setWidth 32)).setWidth 64)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204034
      (mov_r32_r32_effect_step 0x204032 0xc0 (by decide))
      (mov_r32_r32_effect_exact 0x204032 0xc0 (by decide))
      h.pc b204032 rfl rfl
    have z : Changed r k root 0x204034 0 ((((reg (stage r k) 0).setWidth 32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i204034 : Site where
  pc := 0x204034
  step := fun s => s.write 0x204038 (s.g 3 + (s.g 0 <<< 0) + 0x0) (0x0#8)
  guard := fun s P => WritableBytes s (s.g 3 + (s.g 0 <<< 0) + 0x0) 1 P
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.sib 3 (some 0) 0 .none).addr (stage r k) 0x204038 = s.g 3 + (s.g 0 <<< 0) + 0x0 := by
      change reg (stage r k) 3 + (reg (stage r k) 0 <<< 0) + 0x0 = _
      exact (by rw [u.regs,u.regs])
    have wr := u.writeOk g
    rw [←stage_ram,←addr] at wr
    obtain ⟨t,st⟩ := store h 0x204038 (0x0#8) wr
      (mov_m8_imm8_effect_step_data 0x204034 (.sib 3 (some 0) 0 .none) (by decide) (by decide) (by decide) 0x0)
      (mov_m8_imm8_effect_exact_data 0x204034 (.sib 3 (some 0) 0 .none) (by decide) (by decide) (by decide) 0x0)
      ⟨h.pc,wr.valid root⟩ b204034 (by exact Lift.applyWrites_mem_external _ _ _) rfl
      (by intro j; simp [movM8Imm8Effect])
    rw [addr] at st
    exact u.store g o h.covered st (rfl)

def i204038 : Site where
  pc := 0x204038
  step := fun s => s.set 0x20403b 0 ((((s.g 13).setWidth 32)).setWidth 64)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x20403b
      (mov_r32_r32_rex_effect_step 0x204038 0x44 0xe8 (by decide) (by decide))
      (mov_r32_r32_rex_effect_exact 0x204038 0x44 0xe8 (by decide) (by decide))
      h.pc b204038 rfl rfl
    have z : Changed r k root 0x20403b 0 ((((reg (stage r k) 13).setWidth 32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i20403b : Site where
  pc := 0x20403b
  step := fun s => (s.go 0x204042).signal 7 (condHolds 7 (cmpSpec ((s.g 13).setWidth 32) (0xff#32)))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204042
      (cmp_r32_imm32_rex_effect_step 0x20403b 0x41 0xfd 0xff (by decide) (by decide) (by decide))
      (cmp_r32_imm32_rex_effect_exact 0x20403b 0x41 0xfd 0xff (by decide) (by decide) (by decide))
      h.pc b20403b rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    have f : flags t = cmpSpec ((reg (stage r k) 13).setWidth 32) (0xff#32) := exactFlags e.flags
    refine signal (u.keep z) ?_
    rw [cc,(Fetched.result edge o).next o]
    change condHolds 7 (flags t) = _
    rw [f]
    exact (by rw [u.regs])

def i204042 : Site where
  pc := 0x204042
  step := fun s => s.go (if s.bit then 0x204066 else 0x204044)
  guard := fun s _ => s.test = 7
  sound := by
    intro r k root P s o h map u g
    exact u.keep (cond8 o h 7 0x22 s.bit (u.cond g (by decide)) b204042 (by decide))

def i204044 : Site where
  pc := 0x204044
  step := fun s => s.set 0x204047 0 ((((s.g 13).setWidth 32)).setWidth 64)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204047
      (mov_r32_r32_rex_effect_step 0x204044 0x44 0xe8 (by decide) (by decide))
      (mov_r32_r32_rex_effect_exact 0x204044 0x44 0xe8 (by decide) (by decide))
      h.pc b204044 rfl rfl
    have z : Changed r k root 0x204047 0 ((((reg (stage r k) 13).setWidth 32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i204047 : Site where
  pc := 0x204047
  step := fun s => s.go 0x204050
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204050
      (nop_m_effect_step 0x204047 [0x66] (by simp [NopPrefix] <;> decide) (by decide) (.sib 0 (some 0) 0 (.d32 0x0)) (by decide) (by decide) (by decide))
      (nop_m_effect_exact 0x204047 [0x66] (by simp [NopPrefix] <;> decide) (by decide) (.sib 0 (some 0) 0 (.d32 0x0)) (by decide) (by decide) (by decide))
      h.pc b204047 rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    exact u.keep z

def i204050 : Site where
  pc := 0x204050
  step := fun s => (s.go 0x204055).signal 4 (condHolds 4 (cmpSpec (memLoad s.ram (s.g 12 + (s.g 0 <<< 0) + 0x0) 8) (0x2f#8)))
  guard := fun s _ => Readable s (s.g 12 + (s.g 0 <<< 0) + 0x0) 1
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.sib 12 (some 0) 0 .none).addr (stage r k) 0x204055 = s.g 12 + (s.g 0 <<< 0) + 0x0 := by
      change reg (stage r k) 12 + (reg (stage r k) 0 <<< 0) + 0x0 = _
      exact (by rw [u.regs,u.regs])
    have rd := (u.backed g).busData
    rw [←addr] at rd
    obtain ⟨t,edge,e⟩ := plain h 0x204055
      (cmp_m8_imm8_rex_effect_step_data 0x204050 0x41 (by decide) (.sib 12 (some 0) 0 .none) (by decide) (by decide) (by decide) 0x2f)
      (cmp_m8_imm8_rex_effect_exact_data 0x204050 0x41 (by decide) (.sib 12 (some 0) 0 .none) (by decide) (by decide) (by decide) 0x2f)
      ⟨h.pc,rd.limit,rd⟩ b204050 rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    have f : flags t = cmpSpec (memLoad (stage r k).external ((AddrMode.sib 12 (some 0) 0 .none).addr (stage r k) 0x204055) 8) (0x2f#8) := exactFlags e.flags
    refine signal (u.keep z) ?_
    rw [cc,(Fetched.result edge o).next o]
    change condHolds 4 (flags t) = _
    rw [f]
    exact (by rw [Backed.load (n := 8) rd,stage_ram,addr,u.load 8 g])

def i204055 : Site where
  pc := 0x204055
  step := fun s => s.go (if (!s.bit) then 0x204066 else 0x204057)
  guard := fun s _ => s.test = 4
  sound := by
    intro r k root P s o h map u g
    exact u.keep (cond8 o h 5 0xf (!s.bit) (u.ne g) b204055 (by decide))

def i204057 : Site where
  pc := 0x204057
  step := fun s => s.set 0x20405a 0 ((s.g 0) + 1)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x20405a
      (inc_r64_effect_step 0x204057 0x48 0xc0 (by decide) (by decide) (by decide))
      (inc_r64_effect_exact 0x204057 0x48 0xc0 (by decide) (by decide) (by decide))
      h.pc b204057 rfl rfl
    have z : Changed r k root 0x20405a 0 ((reg (stage r k) 0) + 1) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i20405a : Site where
  pc := 0x20405a
  step := fun s => (s.go 0x20405f).signal 4 (condHolds 4 (cmpSpec ((s.g 0).setWidth 32) (0x100#32)))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x20405f
      (cmp_eax_imm32_effect_step 0x20405a 0x100)
      (cmp_eax_imm32_effect_exact 0x20405a 0x100)
      h.pc b20405a rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    have f : flags t = cmpSpec ((reg (stage r k) 0).setWidth 32) (0x100#32) := exactFlags e.flags
    refine signal (u.keep z) ?_
    rw [cc,(Fetched.result edge o).next o]
    change condHolds 4 (flags t) = _
    rw [f]
    exact (by rw [u.regs])

def i20405f : Site where
  pc := 0x20405f
  step := fun s => s.go (if (!s.bit) then 0x204050 else 0x204061)
  guard := fun s _ => s.test = 4
  sound := by
    intro r k root P s o h map u g
    exact u.keep (cond8 o h 5 0xef (!s.bit) (u.ne g) b20405f (by decide))

def i204066 : Site where
  pc := 0x204066
  step := fun s => s.set 0x204069 11 (mergeGPR 8 ((0x1#8)) (s.g 11))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204069
      (mov_r8_imm8_rex_effect_step 0x204066 0x41 (by decide) 0xb3 (by decide) 0x1)
      (mov_r8_imm8_rex_effect_exact 0x204066 0x41 (by decide) 0xb3 (by decide) 0x1)
      h.pc b204066 rfl rfl
    have z : Changed r k root 0x204069 11 (mergeGPR 8 ((0x1#8)) (reg (stage r k) 11)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 11,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i204069 : Site where
  pc := 0x204069
  step := fun s => (s.go 0x20406e).signal 7 (condHolds 7 (cmpSpec ((s.g 0).setWidth 32) (0xff#32)))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x20406e
      (cmp_eax_imm32_effect_step 0x204069 0xff)
      (cmp_eax_imm32_effect_exact 0x204069 0xff)
      h.pc b204069 rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    have f : flags t = cmpSpec ((reg (stage r k) 0).setWidth 32) (0xff#32) := exactFlags e.flags
    refine signal (u.keep z) ?_
    rw [cc,(Fetched.result edge o).next o]
    change condHolds 7 (flags t) = _
    rw [f]
    exact (by rw [u.regs])

def i20406e : Site where
  pc := 0x20406e
  step := fun s => s.go (if s.bit then 0x20407b else 0x204070)
  guard := fun s _ => s.test = 7
  sound := by
    intro r k root P s o h map u g
    exact u.keep (cond8 o h 7 0xb s.bit (u.cond g (by decide)) b20406e (by decide))

def i204070 : Site where
  pc := 0x204070
  step := fun s => s.set 0x204072 0 ((((s.g 0).setWidth 32)).setWidth 64)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204072
      (mov_r32_r32_effect_step 0x204070 0xc0 (by decide))
      (mov_r32_r32_effect_exact 0x204070 0xc0 (by decide))
      h.pc b204070 rfl rfl
    have z : Changed r k root 0x204072 0 ((((reg (stage r k) 0).setWidth 32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i204072 : Site where
  pc := 0x204072
  step := fun s => (s.go 0x204077).signal 4 (condHolds 4 (cmpSpec (memLoad s.ram (s.g 12 + (s.g 0 <<< 0) + 0x0) 8) (0x0#8)))
  guard := fun s _ => Readable s (s.g 12 + (s.g 0 <<< 0) + 0x0) 1
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.sib 12 (some 0) 0 .none).addr (stage r k) 0x204077 = s.g 12 + (s.g 0 <<< 0) + 0x0 := by
      change reg (stage r k) 12 + (reg (stage r k) 0 <<< 0) + 0x0 = _
      exact (by rw [u.regs,u.regs])
    have rd := (u.backed g).busData
    rw [←addr] at rd
    obtain ⟨t,edge,e⟩ := plain h 0x204077
      (cmp_m8_imm8_rex_effect_step_data 0x204072 0x41 (by decide) (.sib 12 (some 0) 0 .none) (by decide) (by decide) (by decide) 0x0)
      (cmp_m8_imm8_rex_effect_exact_data 0x204072 0x41 (by decide) (.sib 12 (some 0) 0 .none) (by decide) (by decide) (by decide) 0x0)
      ⟨h.pc,rd.limit,rd⟩ b204072 rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    have f : flags t = cmpSpec (memLoad (stage r k).external ((AddrMode.sib 12 (some 0) 0 .none).addr (stage r k) 0x204077) 8) (0x0#8) := exactFlags e.flags
    refine signal (u.keep z) ?_
    rw [cc,(Fetched.result edge o).next o]
    change condHolds 4 (flags t) = _
    rw [f]
    exact (by rw [Backed.load (n := 8) rd,stage_ram,addr,u.load 8 g])

def i204077 : Site where
  pc := 0x204077
  step := fun s => s.set 0x20407b 11 (mergeGPR 8 (if s.bit then 1#8 else 0#8) (s.g 11))
  guard := fun s _ => s.test = 4
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x20407b
      (setcc_r8_rex_effect_step 0x204077 4 0x41 (by decide) 0xc3 (by decide) s.bit)
      (setcc_r8_rex_effect_exact 0x204077 4 0x41 (by decide) 0xc3 (by decide) s.bit)
      ⟨h.pc,(u.cond g (by decide))⟩ b204077 rfl rfl
    have z : Changed r k root 0x20407b 11 (mergeGPR 8 (if s.bit then 1#8 else 0#8) (reg (stage r k) 11)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 11,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i20407b : Site where
  pc := 0x20407b
  step := fun s => s.set 0x20407e 0 ((((s.g 8).setWidth 32)).setWidth 64)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x20407e
      (mov_r32_r32_rex_effect_step 0x20407b 0x44 0xc0 (by decide) (by decide))
      (mov_r32_r32_rex_effect_exact 0x20407b 0x44 0xc0 (by decide) (by decide))
      h.pc b20407b rfl rfl
    have z : Changed r k root 0x20407e 0 ((((reg (stage r k) 8).setWidth 32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i20407e : Site where
  pc := 0x20407e
  step := fun s => s.set 0x204085 1 (BitVec.ofInt 64 ((s.g 0).toInt * (0x2068#64).toInt))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204085
      (imul_r64_r64_imm32_effect_step 0x20407e 0x48 (by decide) 0xc8 (by decide) 0x2068)
      (imul_r64_r64_imm32_effect_exact 0x20407e 0x48 (by decide) 0xc8 (by decide) 0x2068)
      h.pc b20407e rfl rfl
    have z : Changed r k root 0x204085 1 (BitVec.ofInt 64 ((reg (stage r k) 0).toInt * (0x2068#64).toInt)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 1,.flags,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i204085 : Site where
  pc := 0x204085
  step := fun s => s.set 0x20408b 2 (((memLoad s.ram (s.g 1 + 0x222af0) 32)).setWidth 64)
  guard := fun s _ => Readable s (s.g 1 + 0x222af0) 4
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 1 (.d32 0x222af0)).addr (stage r k) 0x20408b = s.g 1 + 0x222af0 := by
      change reg (stage r k) 1 + 0x222af0 = _
      exact (by rw [u.regs])
    have rd := (u.backed g).busData
    rw [←addr] at rd
    obtain ⟨t,edge,e⟩ := plain h 0x20408b
      (mov_r32_m32_low_effect_step_data 0x204085 2 (.base 1 (.d32 0x222af0)) (by decide) (by decide) (by decide))
      (mov_r32_m32_low_effect_exact_data 0x204085 2 (.base 1 (.d32 0x222af0)) (by decide) (by decide) (by decide))
      ⟨h.pc,rd.limit,rd⟩ b204085 rfl rfl
    have z : Changed r k root 0x20408b 2 (((memLoad (stage r k).external ((AddrMode.base 1 (.d32 0x222af0)).addr (stage r k) 0x20408b) 32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [Backed.load (n := 32) rd,stage_ram,addr,u.load 32 g])

def i20408b : Site where
  pc := 0x20408b
  step := fun s => s.set 0x20408d 6 ((((s.g 2).setWidth 32)).setWidth 64)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x20408d
      (mov_r32_r32_effect_step 0x20408b 0xd6 (by decide))
      (mov_r32_r32_effect_exact 0x20408b 0xd6 (by decide))
      h.pc b20408b rfl rfl
    have z : Changed r k root 0x20408d 6 ((((reg (stage r k) 2).setWidth 32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i20408d : Site where
  pc := 0x20408d
  step := fun s => s.set 0x204093 6 ((((s.g 6).setWidth 32) &&& (0xf000#32)).setWidth 64)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204093
      (and_r32_imm32_effect_step 0x20408d 0xe6 0xf000 (by decide) (by decide))
      (and_r32_imm32_effect_exact 0x20408d 0xe6 0xf000 (by decide) (by decide))
      h.pc b20408d rfl rfl
    have z : Changed r k root 0x204093 6 ((((reg (stage r k) 6).setWidth 32) &&& (0xf000#32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 6,.flags,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i204093 : Site where
  pc := 0x204093
  step := fun s => s.set 0x20409a 0 ((0xffffffffffffffec#64))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x20409a
      (mov_r64_imm32_effect_step 0x204093 0x48 0xc0 (by decide) (by decide) (by decide) 0xffffffec)
      (mov_r64_imm32_effect_exact 0x204093 0x48 0xc0 (by decide) (by decide) (by decide) 0xffffffec)
      h.pc b204093 rfl rfl
    have z : Changed r k root 0x20409a 0 ((0xffffffffffffffec#64)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl)
    exact u.change z (rfl)

def i20409a : Site where
  pc := 0x20409a
  step := fun s => s.set 0x2040a0 10 (((0x1#32)).setWidth 64)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x2040a0
      (mov_r32_imm32_rex_effect_step 0x20409a 0x41 0xba (by decide) (by unfold MovImmOpcode; decide) 0x1)
      (mov_r32_imm32_rex_effect_exact 0x20409a 0x41 0xba (by decide) (by unfold MovImmOpcode; decide) 0x1)
      h.pc b20409a rfl rfl
    have z : Changed r k root 0x2040a0 10 (((0x1#32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 10,.rip]; simp; exact ne) rfl)
    exact u.change z (rfl)

def i2040a0 : Site where
  pc := 0x2040a0
  step := fun s => (s.go 0x2040a6).signal 4 (condHolds 4 (cmpSpec ((s.g 6).setWidth 32) (0x4000#32)))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x2040a6
      (cmp_r32_imm32_effect_step 0x2040a0 0xfe 0x4000 (by decide) (by decide))
      (cmp_r32_imm32_effect_exact 0x2040a0 0xfe 0x4000 (by decide) (by decide))
      h.pc b2040a0 rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    have f : flags t = cmpSpec ((reg (stage r k) 6).setWidth 32) (0x4000#32) := exactFlags e.flags
    refine signal (u.keep z) ?_
    rw [cc,(Fetched.result edge o).next o]
    change condHolds 4 (flags t) = _
    rw [f]
    exact (by rw [u.regs])

def i2040a6 : Site where
  pc := 0x2040a6
  step := fun s => s.go (if (!s.bit) then 0x203f8d else 0x2040ac)
  guard := fun s _ => s.test = 4
  sound := by
    intro r k root P s o h map u g
    exact u.keep (cond32 o h 5 0xfffffee1 (!s.bit) (u.ne g) b2040a6 (by decide))

def i2040ac : Site where
  pc := 0x2040ac
  step := fun s => s.set 0x2040b2 0 (((memLoad s.ram (s.g 1 + 0x222af4) 32)).setWidth 64)
  guard := fun s _ => Readable s (s.g 1 + 0x222af4) 4
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 1 (.d32 0x222af4)).addr (stage r k) 0x2040b2 = s.g 1 + 0x222af4 := by
      change reg (stage r k) 1 + 0x222af4 = _
      exact (by rw [u.regs])
    have rd := (u.backed g).busData
    rw [←addr] at rd
    obtain ⟨t,edge,e⟩ := plain h 0x2040b2
      (mov_r32_m32_low_effect_step_data 0x2040ac 0 (.base 1 (.d32 0x222af4)) (by decide) (by decide) (by decide))
      (mov_r32_m32_low_effect_exact_data 0x2040ac 0 (.base 1 (.d32 0x222af4)) (by decide) (by decide) (by decide))
      ⟨h.pc,rd.limit,rd⟩ b2040ac rfl rfl
    have z : Changed r k root 0x2040b2 0 (((memLoad (stage r k).external ((AddrMode.base 1 (.d32 0x222af4)).addr (stage r k) 0x2040b2) 32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [Backed.load (n := 32) rd,stage_ram,addr,u.load 32 g])

def i2040b2 : Site where
  pc := 0x2040b2
  step := fun s => s.set 0x2040b4 6 ((((s.g 2).setWidth 32)).setWidth 64)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x2040b4
      (mov_r32_r32_effect_step 0x2040b2 0xd6 (by decide))
      (mov_r32_r32_effect_exact 0x2040b2 0xd6 (by decide))
      h.pc b2040b2 rfl rfl
    have z : Changed r k root 0x2040b4 6 ((((reg (stage r k) 2).setWidth 32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i2040b4 : Site where
  pc := 0x2040b4
  step := fun s => s.set 0x2040b7 6 ((((s.g 6).setWidth 32) >>> 6).setWidth 64)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x2040b7
      (shr_r32_imm8_effect_step 0x2040b4 0xee 0x6 (by decide) (by decide))
      (shr_r32_imm8_effect_exact 0x2040b4 0xee 0x6 (by decide) (by decide))
      h.pc b2040b4 rfl rfl
    have z : Changed r k root 0x2040b7 6 ((((reg (stage r k) 6).setWidth 32) >>> 6).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 6,.flags,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i2040b7 : Site where
  pc := 0x2040b7
  step := fun s => s.set 0x2040bb 7 ((memLoad s.ram (s.g 5 + 0xffffffffffffffb0) 64))
  guard := fun s _ => Readable s (s.g 5 + 0xffffffffffffffb0) 8
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 5 (.d8 0xb0)).addr (stage r k) 0x2040bb = s.g 5 + 0xffffffffffffffb0 := by
      change reg (stage r k) 5 + 0xffffffffffffffb0 = _
      exact (by rw [u.regs])
    have rd := (u.backed g).busData
    rw [←addr] at rd
    obtain ⟨t,edge,e⟩ := plain h 0x2040bb
      (mov_r64_m64_effect_step_data 0x2040b7 0x48 (by decide) 7 (.base 5 (.d8 0xb0)) (by decide) (by decide) (by decide))
      (mov_r64_m64_effect_exact_data 0x2040b7 0x48 (by decide) 7 (.base 5 (.d8 0xb0)) (by decide) (by decide) (by decide))
      ⟨h.pc,rd.limit,rd⟩ b2040b7 rfl rfl
    have z : Changed r k root 0x2040bb 7 ((memLoad (stage r k).external ((AddrMode.base 5 (.d8 0xb0)).addr (stage r k) 0x2040bb) 64)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [Backed.load (n := 64) rd,stage_ram,addr,u.load 64 g])

def i2040bb : Site where
  pc := 0x2040bb
  step := fun s => (s.go 0x2040c1).signal 4 (condHolds 4 (cmpSpec ((s.g 0).setWidth 32) (memLoad s.ram (s.g 7 + 0x2bc) 32)))
  guard := fun s _ => Readable s (s.g 7 + 0x2bc) 4
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 7 (.d32 0x2bc)).addr (stage r k) 0x2040c1 = s.g 7 + 0x2bc := by
      change reg (stage r k) 7 + 0x2bc = _
      exact (by rw [u.regs])
    have rd := (u.backed g).busData
    rw [←addr] at rd
    obtain ⟨t,edge,e⟩ := plain h 0x2040c1
      (cmp_r32_m32_effect_step_data 0x2040bb 0 (.base 7 (.d32 0x2bc)) (by decide) (by decide) (by decide))
      (cmp_r32_m32_effect_exact_data 0x2040bb 0 (.base 7 (.d32 0x2bc)) (by decide) (by decide) (by decide))
      ⟨h.pc,rd.limit,rd⟩ b2040bb rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    have f : flags t = cmpSpec ((reg (stage r k) 0).setWidth 32) (memLoad (stage r k).external ((AddrMode.base 7 (.d32 0x2bc)).addr (stage r k) 0x2040c1) 32) := exactFlags e.flags
    refine signal (u.keep z) ?_
    rw [cc,(Fetched.result edge o).next o]
    change condHolds 4 (flags t) = _
    rw [f]
    exact (by rw [Backed.load (n := 32) rd,stage_ram,addr,u.load 32 g,u.regs])

def i2040c1 : Site where
  pc := 0x2040c1
  step := fun s => s.set 0x2040c4 6 ((if (!s.bit) then ((s.g 2).setWidth 32) else ((s.g 6).setWidth 32)).setWidth 64)
  guard := fun s _ => s.test = 4
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x2040c4
      (cmov_r32_r32_effect_step 0x2040c1 5 0xf2 (by decide) (!s.bit))
      (cmov_r32_r32_effect_exact 0x2040c1 5 0xf2 (by decide) (!s.bit))
      ⟨h.pc,(u.ne g)⟩ b2040c1 rfl rfl
    have z : Changed r k root 0x2040c4 6 ((if (!s.bit) then ((reg (stage r k) 2).setWidth 32) else ((reg (stage r k) 6).setWidth 32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs,u.regs])

def i2040c4 : Site where
  pc := 0x2040c4
  step := fun s => s.set 0x2040cb 0 ((0xfffffffffffffff3#64))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x2040cb
      (mov_r64_imm32_effect_step 0x2040c4 0x48 0xc0 (by decide) (by decide) (by decide) 0xfffffff3)
      (mov_r64_imm32_effect_exact 0x2040c4 0x48 0xc0 (by decide) (by decide) (by decide) 0xfffffff3)
      h.pc b2040c4 rfl rfl
    have z : Changed r k root 0x2040cb 0 ((0xfffffffffffffff3#64)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl)
    exact u.change z (rfl)

def i2040cb : Site where
  pc := 0x2040cb
  step := fun s => (s.go 0x2040cf).signal 4 (((((s.g 6).setWidth 8) &&& (0x1#8)) == 0))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x2040cf
      (test_r8_imm8_effect_step 0x2040cb 0x40 0xc6 0x1 (by decide) (by decide) (by decide))
      (test_r8_imm8_effect_exact 0x2040cb 0x40 0xc6 0x1 (by decide) (by decide) (by decide))
      h.pc b2040cb rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    have f : (flags t).ZF = ((((reg (stage r k) 6).setWidth 8) &&& (0x1#8)) == 0) := e.flags.2.2.2.1
    refine signal (u.keep z) ?_
    rw [cc,(Fetched.result edge o).next o]
    change (flags t).ZF = _
    rw [f]
    exact (by rw [u.regs])

def i2040cf : Site where
  pc := 0x2040cf
  step := fun s => s.go (if s.bit then 0x203f8d else 0x2040d5)
  guard := fun s _ => s.test = 4
  sound := by
    intro r k root P s o h map u g
    exact u.keep (cond32 o h 4 0xfffffeb8 s.bit (u.cond g (by decide)) b2040cf (by decide))

def i2040d5 : Site where
  pc := 0x2040d5
  step := fun s => (s.go 0x2040d8).signal 4 (condHolds 4 (cmpSpec (memLoad s.ram (s.g 3 + 0x0) 8) (0x2e#8)))
  guard := fun s _ => Readable s (s.g 3 + 0x0) 1
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 3 .none).addr (stage r k) 0x2040d8 = s.g 3 + 0x0 := by
      change reg (stage r k) 3 + 0x0 = _
      exact (by rw [u.regs])
    have rd := (u.backed g).busData
    rw [←addr] at rd
    obtain ⟨t,edge,e⟩ := plain h 0x2040d8
      (cmp_m8_imm8_effect_step_data 0x2040d5 (.base 3 .none) (by decide) (by decide) (by decide) 0x2e)
      (cmp_m8_imm8_effect_exact_data 0x2040d5 (.base 3 .none) (by decide) (by decide) (by decide) 0x2e)
      ⟨h.pc,rd.limit,rd⟩ b2040d5 rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    have f : flags t = cmpSpec (memLoad (stage r k).external ((AddrMode.base 3 .none).addr (stage r k) 0x2040d8) 8) (0x2e#8) := exactFlags e.flags
    refine signal (u.keep z) ?_
    rw [cc,(Fetched.result edge o).next o]
    change condHolds 4 (flags t) = _
    rw [f]
    exact (by rw [Backed.load (n := 8) rd,stage_ram,addr,u.load 8 g])

def i2040d8 : Site where
  pc := 0x2040d8
  step := fun s => s.go (if (!s.bit) then 0x2040f5 else 0x2040da)
  guard := fun s _ => s.test = 4
  sound := by
    intro r k root P s o h map u g
    exact u.keep (cond8 o h 5 0x1b (!s.bit) (u.ne g) b2040d8 (by decide))

def i2040da : Site where
  pc := 0x2040da
  step := fun s => s.set 0x2040de 0 (((memLoad s.ram (s.g 3 + 0x1) 8).setWidth 32).setWidth 64)
  guard := fun s _ => Readable s (s.g 3 + 0x1) 1
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 3 (.d8 0x1)).addr (stage r k) 0x2040de = s.g 3 + 0x1 := by
      change reg (stage r k) 3 + 0x1 = _
      exact (by rw [u.regs])
    have rd := (u.backed g).busData
    rw [←addr] at rd
    obtain ⟨t,edge,e⟩ := plain h 0x2040de
      (movzx_r32_m8_effect_step_data 0x2040da 0 (.base 3 (.d8 0x1)) (by decide) (by decide) (by decide))
      (movzx_r32_m8_effect_exact_data 0x2040da 0 (.base 3 (.d8 0x1)) (by decide) (by decide) (by decide))
      ⟨h.pc,rd.limit,rd⟩ b2040da rfl rfl
    have z : Changed r k root 0x2040de 0 (((memLoad (stage r k).external ((AddrMode.base 3 (.d8 0x1)).addr (stage r k) 0x2040de) 8).setWidth 32).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [Backed.load (n := 8) rd,stage_ram,addr,u.load 8 g])

def i2040de : Site where
  pc := 0x2040de
  step := fun s => (s.go 0x2040e0).signal 4 (((((s.g 0).setWidth 32) &&& ((s.g 0).setWidth 32)) == 0))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x2040e0
      (test_r32_r32_effect_step 0x2040de 0xc0 (by decide))
      (test_r32_r32_effect_exact 0x2040de 0xc0 (by decide))
      h.pc b2040de rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    have f : (flags t).ZF = ((((reg (stage r k) 0).setWidth 32) &&& ((reg (stage r k) 0).setWidth 32)) == 0) := e.flags.2.2.2.1
    refine signal (u.keep z) ?_
    rw [cc,(Fetched.result edge o).next o]
    change (flags t).ZF = _
    rw [f]
    exact (by rw [u.regs])

def i2040e0 : Site where
  pc := 0x2040e0
  step := fun s => s.go (if s.bit then 0x204200 else 0x2040e6)
  guard := fun s _ => s.test = 4
  sound := by
    intro r k root P s o h map u g
    exact u.keep (cond32 o h 4 0x11a s.bit (u.cond g (by decide)) b2040e0 (by decide))

def i2040e6 : Site where
  pc := 0x2040e6
  step := fun s => (s.go 0x2040e9).signal 4 (condHolds 4 (cmpSpec ((s.g 0).setWidth 32) (0x2e#32)))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x2040e9
      (cmp_r32_imm8_effect_step 0x2040e6 0xf8 0x2e (by decide) (by decide))
      (cmp_r32_imm8_effect_exact 0x2040e6 0xf8 0x2e (by decide) (by decide))
      h.pc b2040e6 rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    have f : flags t = cmpSpec ((reg (stage r k) 0).setWidth 32) (0x2e#32) := exactFlags e.flags
    refine signal (u.keep z) ?_
    rw [cc,(Fetched.result edge o).next o]
    change condHolds 4 (flags t) = _
    rw [f]
    exact (by rw [u.regs])

def i2040e9 : Site where
  pc := 0x2040e9
  step := fun s => s.go (if (!s.bit) then 0x2040f5 else 0x2040eb)
  guard := fun s _ => s.test = 4
  sound := by
    intro r k root P s o h map u g
    exact u.keep (cond8 o h 5 0xa (!s.bit) (u.ne g) b2040e9 (by decide))

def i2040eb : Site where
  pc := 0x2040eb
  step := fun s => (s.go 0x2040ef).signal 4 (condHolds 4 (cmpSpec (memLoad s.ram (s.g 3 + 0x2) 8) (0x0#8)))
  guard := fun s _ => Readable s (s.g 3 + 0x2) 1
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 3 (.d8 0x2)).addr (stage r k) 0x2040ef = s.g 3 + 0x2 := by
      change reg (stage r k) 3 + 0x2 = _
      exact (by rw [u.regs])
    have rd := (u.backed g).busData
    rw [←addr] at rd
    obtain ⟨t,edge,e⟩ := plain h 0x2040ef
      (cmp_m8_imm8_effect_step_data 0x2040eb (.base 3 (.d8 0x2)) (by decide) (by decide) (by decide) 0x0)
      (cmp_m8_imm8_effect_exact_data 0x2040eb (.base 3 (.d8 0x2)) (by decide) (by decide) (by decide) 0x0)
      ⟨h.pc,rd.limit,rd⟩ b2040eb rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    have f : flags t = cmpSpec (memLoad (stage r k).external ((AddrMode.base 3 (.d8 0x2)).addr (stage r k) 0x2040ef) 8) (0x0#8) := exactFlags e.flags
    refine signal (u.keep z) ?_
    rw [cc,(Fetched.result edge o).next o]
    change condHolds 4 (flags t) = _
    rw [f]
    exact (by rw [Backed.load (n := 8) rd,stage_ram,addr,u.load 8 g])

def i2040ef : Site where
  pc := 0x2040ef
  step := fun s => s.go (if s.bit then 0x20420c else 0x2040f5)
  guard := fun s _ => s.test = 4
  sound := by
    intro r k root P s o h map u g
    exact u.keep (cond32 o h 4 0x117 s.bit (u.cond g (by decide)) b2040ef (by decide))

def i2040f5 : Site where
  pc := 0x2040f5
  step := fun s => s.set 0x2040fc 15 ((0xffffffffffffff01#64))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x2040fc
      (mov_r64_imm32_effect_step 0x2040f5 0x49 0xc7 (by decide) (by decide) (by decide) 0xffffff01)
      (mov_r64_imm32_effect_exact 0x2040f5 0x49 0xc7 (by decide) (by decide) (by decide) 0xffffff01)
      h.pc b2040f5 rfl rfl
    have z : Changed r k root 0x2040fc 15 ((0xffffffffffffff01#64)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 15,.rip]; simp; exact ne) rfl)
    exact u.change z (rfl)

def i2040fc : Site where
  pc := 0x2040fc
  step := fun s => s.set 0x204102 14 (((0x224b70#32)).setWidth 64)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204102
      (mov_r32_imm32_rex_effect_step 0x2040fc 0x41 0xbe (by decide) (by unfold MovImmOpcode; decide) 0x224b70)
      (mov_r32_imm32_rex_effect_exact 0x2040fc 0x41 0xbe (by decide) (by unfold MovImmOpcode; decide) 0x224b70)
      h.pc b2040fc rfl rfl
    have z : Changed r k root 0x204102 14 (((0x224b70#32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 14,.rip]; simp; exact ne) rfl)
    exact u.change z (rfl)

def i204102 : Site where
  pc := 0x204102
  step := fun s => s.write 0x204106 (s.g 5 + 0xffffffffffffffb8) (s.g 0)
  guard := fun s P => WritableBytes s (s.g 5 + 0xffffffffffffffb8) 8 P
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 5 (.d8 0xb8)).addr (stage r k) 0x204106 = s.g 5 + 0xffffffffffffffb8 := by
      change reg (stage r k) 5 + 0xffffffffffffffb8 = _
      exact (by rw [u.regs])
    have wr := u.writeOk g
    rw [←stage_ram,←addr] at wr
    obtain ⟨t,st⟩ := store h 0x204106 (reg (stage r k) 0) wr
      (mov_m64_r64_effect_step_data 0x204102 0x48 (by decide) 0 (.base 5 (.d8 0xb8)) (by decide) (by decide) (by decide))
      (mov_m64_r64_effect_exact_data 0x204102 0x48 (by decide) 0 (.base 5 (.d8 0xb8)) (by decide) (by decide) (by decide))
      ⟨h.pc,wr.valid root⟩ b204102 (by exact Lift.applyWrites_mem_external _ _ _) rfl
      (by intro j; simp [movM64R64Effect])
    rw [addr] at st
    exact u.store g o h.covered st (by rw [u.regs])

def i204106 : Site where
  pc := 0x204106
  step := fun s => s.write 0x20410a (s.g 5 + 0xffffffffffffffd0) ((s.g 8).setWidth 32)
  guard := fun s P => WritableBytes s (s.g 5 + 0xffffffffffffffd0) 4 P
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 5 (.d8 0xd0)).addr (stage r k) 0x20410a = s.g 5 + 0xffffffffffffffd0 := by
      change reg (stage r k) 5 + 0xffffffffffffffd0 = _
      exact (by rw [u.regs])
    have wr := u.writeOk g
    rw [←stage_ram,←addr] at wr
    obtain ⟨t,st⟩ := store h 0x20410a ((reg (stage r k) 8).setWidth 32) wr
      (mov_m32_r32_effect_step_data 0x204106 0x44 (by decide) 0 (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide))
      (mov_m32_r32_effect_exact_data 0x204106 0x44 (by decide) 0 (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide))
      ⟨h.pc,wr.valid root⟩ b204106 (by exact Lift.applyWrites_mem_external _ _ _) rfl
      (by intro j; simp [movM32R32Effect])
    rw [addr] at st
    exact u.store g o h.covered st (by rw [u.regs])

def i20410a : Site where
  pc := 0x20410a
  step := fun s => s.write 0x20410e (s.g 5 + 0xffffffffffffffd7) ((s.g 11).setWidth 8)
  guard := fun s P => WritableBytes s (s.g 5 + 0xffffffffffffffd7) 1 P
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 5 (.d8 0xd7)).addr (stage r k) 0x20410e = s.g 5 + 0xffffffffffffffd7 := by
      change reg (stage r k) 5 + 0xffffffffffffffd7 = _
      exact (by rw [u.regs])
    have wr := u.writeOk g
    rw [←stage_ram,←addr] at wr
    obtain ⟨t,st⟩ := store h 0x20410e ((reg (stage r k) 11).setWidth 8) wr
      (mov_m8_r8_rex_effect_step_data 0x20410a 0x44 (by decide) 3 (.base 5 (.d8 0xd7)) (by decide) (by decide) (by decide))
      (mov_m8_r8_rex_effect_exact_data 0x20410a 0x44 (by decide) 3 (.base 5 (.d8 0xd7)) (by decide) (by decide) (by decide))
      ⟨h.pc,wr.valid root⟩ b20410a (by exact Lift.applyWrites_mem_external _ _ _) rfl
      (by intro j; simp [movM8R8Effect])
    rw [addr] at st
    exact u.store g o h.covered st (by rw [u.regs])

def i20410e : Site where
  pc := 0x20410e
  step := fun s => s.go 0x204110
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    exact u.keep (Transfer.alignBytes o h b20410e)

def i204110 : Site where
  pc := 0x204110
  step := fun s => s.set 0x204112 2 (mergeGPR 8 ((0x1#8)) (s.g 2))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204112
      (mov_r8_imm8_effect_step 0x204110 0xb2 (by decide) 0x1)
      (mov_r8_imm8_effect_exact 0x204110 0xb2 (by decide) 0x1)
      h.pc b204110 rfl rfl
    have z : Changed r k root 0x204112 2 (mergeGPR 8 ((0x1#8)) (reg (stage r k) 2)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i204112 : Site where
  pc := 0x204112
  step := fun s => (s.go 0x204117).signal 4 (condHolds 4 (cmpSpec (memLoad s.ram (s.g 14 + 0xffffffffffffffd8) 64) (0x0#64)))
  guard := fun s _ => Readable s (s.g 14 + 0xffffffffffffffd8) 8
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 14 (.d8 0xd8)).addr (stage r k) 0x204117 = s.g 14 + 0xffffffffffffffd8 := by
      change reg (stage r k) 14 + 0xffffffffffffffd8 = _
      exact (by rw [u.regs])
    have rd := (u.backed g).busData
    rw [←addr] at rd
    obtain ⟨t,edge,e⟩ := plain h 0x204117
      (cmp_m64_imm8_effect_step_data 0x204112 0x49 (by decide) (.base 14 (.d8 0xd8)) (by decide) (by decide) (by decide) 0x0)
      (cmp_m64_imm8_effect_exact_data 0x204112 0x49 (by decide) (.base 14 (.d8 0xd8)) (by decide) (by decide) (by decide) 0x0)
      ⟨h.pc,rd.limit,rd⟩ b204112 rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    have f : flags t = cmpSpec (memLoad (stage r k).external ((AddrMode.base 14 (.d8 0xd8)).addr (stage r k) 0x204117) 64) (0x0#64) := exactFlags e.flags
    refine signal (u.keep z) ?_
    rw [cc,(Fetched.result edge o).next o]
    change condHolds 4 (flags t) = _
    rw [f]
    exact (by rw [Backed.load (n := 64) rd,stage_ram,addr,u.load 64 g])

def i204117 : Site where
  pc := 0x204117
  step := fun s => s.go (if s.bit then 0x204170 else 0x204119)
  guard := fun s _ => s.test = 4
  sound := by
    intro r k root P s o h map u g
    exact u.keep (cond8 o h 4 0x57 s.bit (u.cond g (by decide)) b204117 (by decide))

def i204119 : Site where
  pc := 0x204119
  step := fun s => (s.go 0x20411e).signal 4 (condHolds 4 (cmpSpec (memLoad s.ram (s.g 14 + 0xfffffffffffffff4) 32) (0x0#32)))
  guard := fun s _ => Readable s (s.g 14 + 0xfffffffffffffff4) 4
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 14 (.d8 0xf4)).addr (stage r k) 0x20411e = s.g 14 + 0xfffffffffffffff4 := by
      change reg (stage r k) 14 + 0xfffffffffffffff4 = _
      exact (by rw [u.regs])
    have rd := (u.backed g).busData
    rw [←addr] at rd
    obtain ⟨t,edge,e⟩ := plain h 0x20411e
      (cmp_m32_imm8_rex_effect_step_data 0x204119 0x41 (by decide) (.base 14 (.d8 0xf4)) (by decide) (by decide) (by decide) 0x0)
      (cmp_m32_imm8_rex_effect_exact_data 0x204119 0x41 (by decide) (.base 14 (.d8 0xf4)) (by decide) (by decide) (by decide) 0x0)
      ⟨h.pc,rd.limit,rd⟩ b204119 rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    have f : flags t = cmpSpec (memLoad (stage r k).external ((AddrMode.base 14 (.d8 0xf4)).addr (stage r k) 0x20411e) 32) (0x0#32) := exactFlags e.flags
    refine signal (u.keep z) ?_
    rw [cc,(Fetched.result edge o).next o]
    change condHolds 4 (flags t) = _
    rw [f]
    exact (by rw [Backed.load (n := 32) rd,stage_ram,addr,u.load 32 g])

def i20411e : Site where
  pc := 0x20411e
  step := fun s => s.go (if s.bit then 0x204180 else 0x204120)
  guard := fun s _ => s.test = 4
  sound := by
    intro r k root P s o h map u g
    exact u.keep (cond8 o h 4 0x60 s.bit (u.cond g (by decide)) b20411e (by decide))

def i204120 : Site where
  pc := 0x204120
  step := fun s => (s.go 0x204124).signal 4 (condHolds 4 (cmpSpec (memLoad s.ram (s.g 14 + 0xfffffffffffffff0) 32) ((s.g 8).setWidth 32)))
  guard := fun s _ => Readable s (s.g 14 + 0xfffffffffffffff0) 4
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 14 (.d8 0xf0)).addr (stage r k) 0x204124 = s.g 14 + 0xfffffffffffffff0 := by
      change reg (stage r k) 14 + 0xfffffffffffffff0 = _
      exact (by rw [u.regs])
    have rd := (u.backed g).busData
    rw [←addr] at rd
    obtain ⟨t,edge,e⟩ := plain h 0x204124
      (cmp_m32_r32_rex_effect_step_data 0x204120 0x45 (by decide) 0 (.base 14 (.d8 0xf0)) (by decide) (by decide) (by decide))
      (cmp_m32_r32_rex_effect_exact_data 0x204120 0x45 (by decide) 0 (.base 14 (.d8 0xf0)) (by decide) (by decide) (by decide))
      ⟨h.pc,rd.limit,rd⟩ b204120 rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    have f : flags t = cmpSpec (memLoad (stage r k).external ((AddrMode.base 14 (.d8 0xf0)).addr (stage r k) 0x204124) 32) ((reg (stage r k) 8).setWidth 32) := exactFlags e.flags
    refine signal (u.keep z) ?_
    rw [cc,(Fetched.result edge o).next o]
    change condHolds 4 (flags t) = _
    rw [f]
    exact (by rw [Backed.load (n := 32) rd,stage_ram,addr,u.load 32 g,u.regs])

def i204124 : Site where
  pc := 0x204124
  step := fun s => s.go (if (!s.bit) then 0x204170 else 0x204126)
  guard := fun s _ => s.test = 4
  sound := by
    intro r k root P s o h map u g
    exact u.keep (cond8 o h 5 0x4a (!s.bit) (u.ne g) b204124 (by decide))

def i204126 : Site where
  pc := 0x204126
  step := fun s => s.set 0x204129 7 ((s.g 14))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204129
      (mov_r64_r64_effect_step 0x204126 0x4c 0xf7 (by decide) (by decide))
      (mov_r64_r64_effect_exact 0x204126 0x4c 0xf7 (by decide) (by decide))
      h.pc b204126 rfl rfl
    have z : Changed r k root 0x204129 7 ((reg (stage r k) 14)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i204129 : Site where
  pc := 0x204129
  step := fun s => s.set 0x20412c 6 ((s.g 3))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x20412c
      (mov_r64_r64_effect_step 0x204129 0x48 0xde (by decide) (by decide))
      (mov_r64_r64_effect_exact 0x204129 0x48 0xde (by decide) (by decide))
      h.pc b204129 rfl rfl
    have z : Changed r k root 0x20412c 6 ((reg (stage r k) 3)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i20412c : Site where
  pc := 0x20412c
  step := fun s => s.set 0x20412f 3 ((s.g 9))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x20412f
      (mov_r64_r64_effect_step 0x20412c 0x4c 0xcb (by decide) (by decide))
      (mov_r64_r64_effect_exact 0x20412c 0x4c 0xcb (by decide) (by decide))
      h.pc b20412c rfl rfl
    have z : Changed r k root 0x20412f 3 ((reg (stage r k) 9)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 3,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i20412f : Site where
  pc := 0x20412f
  step := fun s => s.push 0x207020 0x204134
  guard := fun s P => StackSlot s P
  sound := by
    intro r k root P s o h map u g
    exact u.push g (call o h (by rw [u.regs]) (u.cell g.cell) 0x2eec b20412f (by decide)) rfl

def i204134 : Site where
  pc := 0x204134
  step := fun s => s.set 0x204136 2 (mergeGPR 8 ((0x1#8)) (s.g 2))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204136
      (mov_r8_imm8_effect_step 0x204134 0xb2 (by decide) 0x1)
      (mov_r8_imm8_effect_exact 0x204134 0xb2 (by decide) 0x1)
      h.pc b204134 rfl rfl
    have z : Changed r k root 0x204136 2 (mergeGPR 8 ((0x1#8)) (reg (stage r k) 2)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i204136 : Site where
  pc := 0x204136
  step := fun s => s.set 0x20413b 11 (((memLoad s.ram (s.g 5 + 0xffffffffffffffd7) 8).setWidth 32).setWidth 64)
  guard := fun s _ => Readable s (s.g 5 + 0xffffffffffffffd7) 1
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 5 (.d8 0xd7)).addr (stage r k) 0x20413b = s.g 5 + 0xffffffffffffffd7 := by
      change reg (stage r k) 5 + 0xffffffffffffffd7 = _
      exact (by rw [u.regs])
    have rd := (u.backed g).busData
    rw [←addr] at rd
    obtain ⟨t,edge,e⟩ := plain h 0x20413b
      (movzx_r32_m8_rex_effect_step_data 0x204136 0x44 (by decide) 3 (.base 5 (.d8 0xd7)) (by decide) (by decide) (by decide))
      (movzx_r32_m8_rex_effect_exact_data 0x204136 0x44 (by decide) 3 (.base 5 (.d8 0xd7)) (by decide) (by decide) (by decide))
      ⟨h.pc,rd.limit,rd⟩ b204136 rfl rfl
    have z : Changed r k root 0x20413b 11 (((memLoad (stage r k).external ((AddrMode.base 5 (.d8 0xd7)).addr (stage r k) 0x20413b) 8).setWidth 32).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 11,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [Backed.load (n := 8) rd,stage_ram,addr,u.load 8 g])

def i20413b : Site where
  pc := 0x20413b
  step := fun s => s.set 0x204141 10 (((0x1#32)).setWidth 64)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204141
      (mov_r32_imm32_rex_effect_step 0x20413b 0x41 0xba (by decide) (by unfold MovImmOpcode; decide) 0x1)
      (mov_r32_imm32_rex_effect_exact 0x20413b 0x41 0xba (by decide) (by unfold MovImmOpcode; decide) 0x1)
      h.pc b20413b rfl rfl
    have z : Changed r k root 0x204141 10 (((0x1#32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 10,.rip]; simp; exact ne) rfl)
    exact u.change z (rfl)

def i204141 : Site where
  pc := 0x204141
  step := fun s => s.set 0x204144 9 ((s.g 3))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204144
      (mov_r64_r64_effect_step 0x204141 0x49 0xd9 (by decide) (by decide))
      (mov_r64_r64_effect_exact 0x204141 0x49 0xd9 (by decide) (by decide))
      h.pc b204141 rfl rfl
    have z : Changed r k root 0x204144 9 ((reg (stage r k) 3)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 9,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i204144 : Site where
  pc := 0x204144
  step := fun s => s.set 0x204148 8 (((memLoad s.ram (s.g 5 + 0xffffffffffffffd0) 32)).setWidth 64)
  guard := fun s _ => Readable s (s.g 5 + 0xffffffffffffffd0) 4
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 5 (.d8 0xd0)).addr (stage r k) 0x204148 = s.g 5 + 0xffffffffffffffd0 := by
      change reg (stage r k) 5 + 0xffffffffffffffd0 = _
      exact (by rw [u.regs])
    have rd := (u.backed g).busData
    rw [←addr] at rd
    obtain ⟨t,edge,e⟩ := plain h 0x204148
      (mov_r32_m32_effect_step_data 0x204144 0x44 (by decide) 0 (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide))
      (mov_r32_m32_effect_exact_data 0x204144 0x44 (by decide) 0 (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide))
      ⟨h.pc,rd.limit,rd⟩ b204144 rfl rfl
    have z : Changed r k root 0x204148 8 (((memLoad (stage r k).external ((AddrMode.base 5 (.d8 0xd0)).addr (stage r k) 0x204148) 32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 8,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [Backed.load (n := 32) rd,stage_ram,addr,u.load 32 g])

def i204148 : Site where
  pc := 0x204148
  step := fun s => s.set 0x20414c 3 ((memLoad s.ram (s.g 5 + 0xffffffffffffffa8) 64))
  guard := fun s _ => Readable s (s.g 5 + 0xffffffffffffffa8) 8
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 5 (.d8 0xa8)).addr (stage r k) 0x20414c = s.g 5 + 0xffffffffffffffa8 := by
      change reg (stage r k) 5 + 0xffffffffffffffa8 = _
      exact (by rw [u.regs])
    have rd := (u.backed g).busData
    rw [←addr] at rd
    obtain ⟨t,edge,e⟩ := plain h 0x20414c
      (mov_r64_m64_effect_step_data 0x204148 0x48 (by decide) 3 (.base 5 (.d8 0xa8)) (by decide) (by decide) (by decide))
      (mov_r64_m64_effect_exact_data 0x204148 0x48 (by decide) 3 (.base 5 (.d8 0xa8)) (by decide) (by decide) (by decide))
      ⟨h.pc,rd.limit,rd⟩ b204148 rfl rfl
    have z : Changed r k root 0x20414c 3 ((memLoad (stage r k).external ((AddrMode.base 5 (.d8 0xa8)).addr (stage r k) 0x20414c) 64)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 3,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [Backed.load (n := 64) rd,stage_ram,addr,u.load 64 g])

def i20414c : Site where
  pc := 0x20414c
  step := fun s => s.set 0x20414e 1 (mergeGPR 8 ((0x1#8)) (s.g 1))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x20414e
      (mov_r8_imm8_effect_step 0x20414c 0xb1 (by decide) 0x1)
      (mov_r8_imm8_effect_exact 0x20414c 0xb1 (by decide) 0x1)
      h.pc b20414c rfl rfl
    have z : Changed r k root 0x20414e 1 (mergeGPR 8 ((0x1#8)) (reg (stage r k) 1)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i20414e : Site where
  pc := 0x20414e
  step := fun s => (s.go 0x204150).signal 4 (((((s.g 0).setWidth 32) &&& ((s.g 0).setWidth 32)) == 0))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204150
      (test_r32_r32_effect_step 0x20414e 0xc0 (by decide))
      (test_r32_r32_effect_exact 0x20414e 0xc0 (by decide))
      h.pc b20414e rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    have f : (flags t).ZF = ((((reg (stage r k) 0).setWidth 32) &&& ((reg (stage r k) 0).setWidth 32)) == 0) := e.flags.2.2.2.1
    refine signal (u.keep z) ?_
    rw [cc,(Fetched.result edge o).next o]
    change (flags t).ZF = _
    rw [f]
    exact (by rw [u.regs])

def i204150 : Site where
  pc := 0x204150
  step := fun s => s.go (if s.bit then 0x204182 else 0x204152)
  guard := fun s _ => s.test = 4
  sound := by
    intro r k root P s o h map u g
    exact u.keep (cond8 o h 4 0x30 s.bit (u.cond g (by decide)) b204150 (by decide))

def i204152 : Site where
  pc := 0x204152
  step := fun s => s.set 0x204159 0 ((s.g 15 + 0x100))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204159
      (lea_r64_effect_step 0x204152 0x49 (by decide) 0 (.base 15 (.d32 0x100)) (by decide) (by decide) (by decide))
      (lea_r64_effect_exact 0x204152 0x49 (by decide) 0 (.base 15 (.d32 0x100)) (by decide) (by decide) (by decide))
      h.pc b204152 rfl rfl
    have z : Changed r k root 0x204159 0 ((reg (stage r k) 15 + 0x100)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i204159 : Site where
  pc := 0x204159
  step := fun s => s.write 0x20415d (s.g 5 + 0xffffffffffffffb8) (s.g 0)
  guard := fun s P => WritableBytes s (s.g 5 + 0xffffffffffffffb8) 8 P
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 5 (.d8 0xb8)).addr (stage r k) 0x20415d = s.g 5 + 0xffffffffffffffb8 := by
      change reg (stage r k) 5 + 0xffffffffffffffb8 = _
      exact (by rw [u.regs])
    have wr := u.writeOk g
    rw [←stage_ram,←addr] at wr
    obtain ⟨t,st⟩ := store h 0x20415d (reg (stage r k) 0) wr
      (mov_m64_r64_effect_step_data 0x204159 0x48 (by decide) 0 (.base 5 (.d8 0xb8)) (by decide) (by decide) (by decide))
      (mov_m64_r64_effect_exact_data 0x204159 0x48 (by decide) 0 (.base 5 (.d8 0xb8)) (by decide) (by decide) (by decide))
      ⟨h.pc,wr.valid root⟩ b204159 (by exact Lift.applyWrites_mem_external _ _ _) rfl
      (by intro j; simp [movM64R64Effect])
    rw [addr] at st
    exact u.store g o h.covered st (by rw [u.regs])

def i20415d : Site where
  pc := 0x20415d
  step := fun s => s.set 0x20415f 1 ((((s.g 1).setWidth 32) ^^^ ((s.g 1).setWidth 32)).setWidth 64)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x20415f
      (xor_r32_r32_effect_step 0x20415d 0xc9 (by decide))
      (xor_r32_r32_effect_exact 0x20415d 0xc9 (by decide))
      h.pc b20415d rfl rfl
    have z : Changed r k root 0x20415f 1 ((((reg (stage r k) 1).setWidth 32) ^^^ ((reg (stage r k) 1).setWidth 32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 1,.flags,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i20415f : Site where
  pc := 0x20415f
  step := fun s => (s.go 0x204161).signal 4 (((((s.g 1).setWidth 8) &&& ((s.g 1).setWidth 8)) == 0))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204161
      (test_r8_r8_effect_step 0x20415f 0xc9 (by decide) (by decide) (by decide))
      (test_r8_r8_effect_exact 0x20415f 0xc9 (by decide) (by decide) (by decide))
      h.pc b20415f rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    have f : (flags t).ZF = ((((reg (stage r k) 1).setWidth 8) &&& ((reg (stage r k) 1).setWidth 8)) == 0) := e.flags.2.2.2.1
    refine signal (u.keep z) ?_
    rw [cc,(Fetched.result edge o).next o]
    change (flags t).ZF = _
    rw [f]
    exact (by rw [u.regs])

def i204161 : Site where
  pc := 0x204161
  step := fun s => s.go (if (!s.bit) then 0x204186 else 0x204163)
  guard := fun s _ => s.test = 4
  sound := by
    intro r k root P s o h map u g
    exact u.keep (cond8 o h 5 0x23 (!s.bit) (u.ne g) b204161 (by decide))

def i204163 : Site where
  pc := 0x204163
  step := fun s => s.go 0x2041c9
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    exact u.keep (jump8 o h 0x64 b204163 (by decide))

def i204170 : Site where
  pc := 0x204170
  step := fun s => s.set 0x204172 1 (mergeGPR 8 ((0x1#8)) (s.g 1))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204172
      (mov_r8_imm8_effect_step 0x204170 0xb1 (by decide) 0x1)
      (mov_r8_imm8_effect_exact 0x204170 0xb1 (by decide) 0x1)
      h.pc b204170 rfl rfl
    have z : Changed r k root 0x204172 1 (mergeGPR 8 ((0x1#8)) (reg (stage r k) 1)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i204172 : Site where
  pc := 0x204172
  step := fun s => (s.go 0x204174).signal 4 (((((s.g 1).setWidth 8) &&& ((s.g 1).setWidth 8)) == 0))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204174
      (test_r8_r8_effect_step 0x204172 0xc9 (by decide) (by decide) (by decide))
      (test_r8_r8_effect_exact 0x204172 0xc9 (by decide) (by decide) (by decide))
      h.pc b204172 rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    have f : (flags t).ZF = ((((reg (stage r k) 1).setWidth 8) &&& ((reg (stage r k) 1).setWidth 8)) == 0) := e.flags.2.2.2.1
    refine signal (u.keep z) ?_
    rw [cc,(Fetched.result edge o).next o]
    change (flags t).ZF = _
    rw [f]
    exact (by rw [u.regs])

def i204174 : Site where
  pc := 0x204174
  step := fun s => s.go (if (!s.bit) then 0x204186 else 0x204176)
  guard := fun s _ => s.test = 4
  sound := by
    intro r k root P s o h map u g
    exact u.keep (cond8 o h 5 0x10 (!s.bit) (u.ne g) b204174 (by decide))

def i204180 : Site where
  pc := 0x204180
  step := fun s => s.set 0x204182 1 (mergeGPR 8 ((0x1#8)) (s.g 1))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204182
      (mov_r8_imm8_effect_step 0x204180 0xb1 (by decide) 0x1)
      (mov_r8_imm8_effect_exact 0x204180 0xb1 (by decide) 0x1)
      h.pc b204180 rfl rfl
    have z : Changed r k root 0x204182 1 (mergeGPR 8 ((0x1#8)) (reg (stage r k) 1)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i204182 : Site where
  pc := 0x204182
  step := fun s => (s.go 0x204184).signal 4 (((((s.g 1).setWidth 8) &&& ((s.g 1).setWidth 8)) == 0))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204184
      (test_r8_r8_effect_step 0x204182 0xc9 (by decide) (by decide) (by decide))
      (test_r8_r8_effect_exact 0x204182 0xc9 (by decide) (by decide) (by decide))
      h.pc b204182 rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    have f : (flags t).ZF = ((((reg (stage r k) 1).setWidth 8) &&& ((reg (stage r k) 1).setWidth 8)) == 0) := e.flags.2.2.2.1
    refine signal (u.keep z) ?_
    rw [cc,(Fetched.result edge o).next o]
    change (flags t).ZF = _
    rw [f]
    exact (by rw [u.regs])

def i204184 : Site where
  pc := 0x204184
  step := fun s => s.go (if s.bit then 0x2041c9 else 0x204186)
  guard := fun s _ => s.test = 4
  sound := by
    intro r k root P s o h map u g
    exact u.keep (cond8 o h 4 0x43 s.bit (u.cond g (by decide)) b204184 (by decide))

def i204186 : Site where
  pc := 0x204186
  step := fun s => s.set 0x20418d 14 ((s.g 14) + (0x2068#64))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x20418d
      (add_r64_imm32_effect_step 0x204186 0x49 0xc6 0x2068 (by decide) (by decide) (by decide))
      (add_r64_imm32_effect_exact 0x204186 0x49 0xc6 0x2068 (by decide) (by decide) (by decide))
      h.pc b204186 rfl rfl
    have z : Changed r k root 0x20418d 14 ((reg (stage r k) 14) + (0x2068#64)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 14,.flags,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i20418d : Site where
  pc := 0x20418d
  step := fun s => (s.set 0x204190 15 ((s.g 15) + 1)).signal 4 (((s.g 15) + 1 == 0))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204190
      (inc_r64_effect_step 0x20418d 0x49 0xc7 (by decide) (by decide) (by decide))
      (inc_r64_effect_exact 0x20418d 0x49 0xc7 (by decide) (by decide) (by decide))
      h.pc b20418d rfl rfl
    have z : Changed r k root 0x204190 15 ((reg (stage r k) 15) + 1) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 15,.flags,.rip]; simp; exact ne) rfl)
    refine signal (u.change z (by rw [u.regs])) ?_
    rw [cc,(Fetched.result edge o).next o]
    have f : (flags t).ZF = ((reg (stage r k) 15) + 1 == 0) := e.flags.2.2.2.1
    change (flags t).ZF = _
    rw [f]
    exact (by rw [u.regs])

def i204190 : Site where
  pc := 0x204190
  step := fun s => s.go (if (!s.bit) then 0x204110 else 0x204196)
  guard := fun s _ => s.test = 4
  sound := by
    intro r k root P s o h map u g
    exact u.keep (cond32 o h 5 0xffffff7a (!s.bit) (u.ne g) b204190 (by decide))

def i204196 : Site where
  pc := 0x204196
  step := fun s => s.set 0x20419b 1 (((0xffffffff#32)).setWidth 64)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x20419b
      (mov_r32_imm32_effect_step 0x204196 0xb9 (by unfold MovImmOpcode; decide) 0xffffffff)
      (mov_r32_imm32_effect_exact 0x204196 0xb9 (by unfold MovImmOpcode; decide) 0xffffffff)
      h.pc b204196 rfl rfl
    have z : Changed r k root 0x20419b 1 (((0xffffffff#32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl)
    exact u.change z (rfl)

def i20419b : Site where
  pc := 0x20419b
  step := fun s => s.set 0x20419f 14 ((memLoad s.ram (s.g 5 + 0xffffffffffffffc0) 64))
  guard := fun s _ => Readable s (s.g 5 + 0xffffffffffffffc0) 8
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 5 (.d8 0xc0)).addr (stage r k) 0x20419f = s.g 5 + 0xffffffffffffffc0 := by
      change reg (stage r k) 5 + 0xffffffffffffffc0 = _
      exact (by rw [u.regs])
    have rd := (u.backed g).busData
    rw [←addr] at rd
    obtain ⟨t,edge,e⟩ := plain h 0x20419f
      (mov_r64_m64_effect_step_data 0x20419b 0x4c (by decide) 6 (.base 5 (.d8 0xc0)) (by decide) (by decide) (by decide))
      (mov_r64_m64_effect_exact_data 0x20419b 0x4c (by decide) 6 (.base 5 (.d8 0xc0)) (by decide) (by decide) (by decide))
      ⟨h.pc,rd.limit,rd⟩ b20419b rfl rfl
    have z : Changed r k root 0x20419f 14 ((memLoad (stage r k).external ((AddrMode.base 5 (.d8 0xc0)).addr (stage r k) 0x20419f) 64)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 14,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [Backed.load (n := 64) rd,stage_ram,addr,u.load 64 g])

def i20419f : Site where
  pc := 0x20419f
  step := fun s => s.set 0x2041a3 15 ((memLoad s.ram (s.g 5 + 0xffffffffffffffc8) 64))
  guard := fun s _ => Readable s (s.g 5 + 0xffffffffffffffc8) 8
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 5 (.d8 0xc8)).addr (stage r k) 0x2041a3 = s.g 5 + 0xffffffffffffffc8 := by
      change reg (stage r k) 5 + 0xffffffffffffffc8 = _
      exact (by rw [u.regs])
    have rd := (u.backed g).busData
    rw [←addr] at rd
    obtain ⟨t,edge,e⟩ := plain h 0x2041a3
      (mov_r64_m64_effect_step_data 0x20419f 0x4c (by decide) 7 (.base 5 (.d8 0xc8)) (by decide) (by decide) (by decide))
      (mov_r64_m64_effect_exact_data 0x20419f 0x4c (by decide) 7 (.base 5 (.d8 0xc8)) (by decide) (by decide) (by decide))
      ⟨h.pc,rd.limit,rd⟩ b20419f rfl rfl
    have z : Changed r k root 0x2041a3 15 ((memLoad (stage r k).external ((AddrMode.base 5 (.d8 0xc8)).addr (stage r k) 0x2041a3) 64)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 15,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [Backed.load (n := 64) rd,stage_ram,addr,u.load 64 g])

def i2041a3 : Site where
  pc := 0x2041a3
  step := fun s => (s.go 0x2041a6).signal 4 (((((s.g 11).setWidth 8) &&& ((s.g 11).setWidth 8)) == 0))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x2041a6
      (test_r8_r8_rex_effect_step 0x2041a3 0x45 0xdb (by decide) (by decide))
      (test_r8_r8_rex_effect_exact 0x2041a3 0x45 0xdb (by decide) (by decide))
      h.pc b2041a3 rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    have f : (flags t).ZF = ((((reg (stage r k) 11).setWidth 8) &&& ((reg (stage r k) 11).setWidth 8)) == 0) := e.flags.2.2.2.1
    refine signal (u.keep z) ?_
    rw [cc,(Fetched.result edge o).next o]
    change (flags t).ZF = _
    rw [f]
    exact (by rw [u.regs])

def i2041a6 : Site where
  pc := 0x2041a6
  step := fun s => s.go (if (!s.bit) then 0x2041da else 0x2041a8)
  guard := fun s _ => s.test = 4
  sound := by
    intro r k root P s o h map u g
    exact u.keep (cond8 o h 5 0x32 (!s.bit) (u.ne g) b2041a6 (by decide))

def i2041a8 : Site where
  pc := 0x2041a8
  step := fun s => s.set 0x2041ab 10 ((((s.g 10).setWidth 32) ^^^ ((s.g 10).setWidth 32)).setWidth 64)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x2041ab
      (xor_r32_r32_rex_effect_step 0x2041a8 0x45 0xd2 (by decide) (by decide))
      (xor_r32_r32_rex_effect_exact 0x2041a8 0x45 0xd2 (by decide) (by decide))
      h.pc b2041a8 rfl rfl
    have z : Changed r k root 0x2041ab 10 ((((reg (stage r k) 10).setWidth 32) ^^^ ((reg (stage r k) 10).setWidth 32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 10,.flags,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i2041ab : Site where
  pc := 0x2041ab
  step := fun s => (s.go 0x2041ae).signal 4 (condHolds 4 (cmpSpec ((s.g 1).setWidth 32) (0xffffffff#32)))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x2041ae
      (cmp_r32_imm8_effect_step 0x2041ab 0xf9 0xff (by decide) (by decide))
      (cmp_r32_imm8_effect_exact 0x2041ab 0xf9 0xff (by decide) (by decide))
      h.pc b2041ab rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    have f : flags t = cmpSpec ((reg (stage r k) 1).setWidth 32) (0xffffffff#32) := exactFlags e.flags
    refine signal (u.keep z) ?_
    rw [cc,(Fetched.result edge o).next o]
    change condHolds 4 (flags t) = _
    rw [f]
    exact (by rw [u.regs])

def i2041ae : Site where
  pc := 0x2041ae
  step := fun s => (s.set 0x2041b2 8 ((if (!s.bit) then ((s.g 1).setWidth 32) else ((s.g 8).setWidth 32)).setWidth 64)).signal s.test s.bit
  guard := fun s _ => s.test = 4
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x2041b2
      (cmov_r32_r32_rex_effect_step 0x2041ae 5 0x44 (by decide) 0xc1 (by decide) (!s.bit))
      (cmov_r32_r32_rex_effect_exact 0x2041ae 5 0x44 (by decide) 0xc1 (by decide) (!s.bit))
      ⟨h.pc,(u.ne g)⟩ b2041ae rfl rfl
    have z : Changed r k root 0x2041b2 8 ((if (!s.bit) then ((reg (stage r k) 1).setWidth 32) else ((reg (stage r k) 8).setWidth 32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 8,.rip]; simp; exact ne) rfl)
    refine carry u (u.change z (by rw [u.regs,u.regs])) ?_
    rw [(Fetched.result edge o).next o]
    exact e.agrees.agree .flags (by simp) rfl

def i2041b2 : Site where
  pc := 0x2041b2
  step := fun s => (s.set 0x2041b6 10 (mergeGPR 8 (if s.bit then 1#8 else 0#8) (s.g 10))).signal s.test s.bit
  guard := fun s _ => s.test = 4
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x2041b6
      (setcc_r8_rex_effect_step 0x2041b2 4 0x41 (by decide) 0xc2 (by decide) s.bit)
      (setcc_r8_rex_effect_exact 0x2041b2 4 0x41 (by decide) 0xc2 (by decide) s.bit)
      ⟨h.pc,(u.cond g (by decide))⟩ b2041b2 rfl rfl
    have z : Changed r k root 0x2041b6 10 (mergeGPR 8 (if s.bit then 1#8 else 0#8) (reg (stage r k) 10)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 10,.rip]; simp; exact ne) rfl)
    refine carry u (u.change z (by rw [u.regs])) ?_
    rw [(Fetched.result edge o).next o]
    exact e.agrees.agree .flags (by simp) rfl

def i2041b6 : Site where
  pc := 0x2041b6
  step := fun s => (s.set 0x2041bd 0 ((0xfffffffffffffffe#64))).signal s.test s.bit
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x2041bd
      (mov_r64_imm32_effect_step 0x2041b6 0x48 0xc0 (by decide) (by decide) (by decide) 0xfffffffe)
      (mov_r64_imm32_effect_exact 0x2041b6 0x48 0xc0 (by decide) (by decide) (by decide) 0xfffffffe)
      h.pc b2041b6 rfl rfl
    have z : Changed r k root 0x2041bd 0 ((0xfffffffffffffffe#64)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl)
    refine carry u (u.change z (rfl)) ?_
    rw [(Fetched.result edge o).next o]
    exact e.agrees.agree .flags (by simp) rfl

def i2041bd : Site where
  pc := 0x2041bd
  step := fun s => s.set 0x2041c1 9 (if s.bit then (s.g 0) else (s.g 9))
  guard := fun s _ => s.test = 4
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x2041c1
      (cmov_r64_r64_effect_step 0x2041bd 4 0x4c (by decide) 0xc8 (by decide) s.bit)
      (cmov_r64_r64_effect_exact 0x2041bd 4 0x4c (by decide) 0xc8 (by decide) s.bit)
      ⟨h.pc,(u.cond g (by decide))⟩ b2041bd rfl rfl
    have z : Changed r k root 0x2041c1 9 (if s.bit then (reg (stage r k) 0) else (reg (stage r k) 9)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 9,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs,u.regs])

def i2041c1 : Site where
  pc := 0x2041c1
  step := fun s => s.set 0x2041c4 0 ((s.g 9))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x2041c4
      (mov_r64_r64_effect_step 0x2041c1 0x4c 0xc8 (by decide) (by decide))
      (mov_r64_r64_effect_exact 0x2041c1 0x4c 0xc8 (by decide) (by decide))
      h.pc b2041c1 rfl rfl
    have z : Changed r k root 0x2041c4 0 ((reg (stage r k) 9)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i2041c4 : Site where
  pc := 0x2041c4
  step := fun s => s.go 0x203f8d
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    exact u.keep (jump32 o h 0xfffffdc4 b2041c4 (by decide))

def i2041c9 : Site where
  pc := 0x2041c9
  step := fun s => s.set 0x2041cd 14 ((memLoad s.ram (s.g 5 + 0xffffffffffffffc0) 64))
  guard := fun s _ => Readable s (s.g 5 + 0xffffffffffffffc0) 8
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 5 (.d8 0xc0)).addr (stage r k) 0x2041cd = s.g 5 + 0xffffffffffffffc0 := by
      change reg (stage r k) 5 + 0xffffffffffffffc0 = _
      exact (by rw [u.regs])
    have rd := (u.backed g).busData
    rw [←addr] at rd
    obtain ⟨t,edge,e⟩ := plain h 0x2041cd
      (mov_r64_m64_effect_step_data 0x2041c9 0x4c (by decide) 6 (.base 5 (.d8 0xc0)) (by decide) (by decide) (by decide))
      (mov_r64_m64_effect_exact_data 0x2041c9 0x4c (by decide) 6 (.base 5 (.d8 0xc0)) (by decide) (by decide) (by decide))
      ⟨h.pc,rd.limit,rd⟩ b2041c9 rfl rfl
    have z : Changed r k root 0x2041cd 14 ((memLoad (stage r k).external ((AddrMode.base 5 (.d8 0xc0)).addr (stage r k) 0x2041cd) 64)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 14,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [Backed.load (n := 64) rd,stage_ram,addr,u.load 64 g])

def i2041cd : Site where
  pc := 0x2041cd
  step := fun s => s.set 0x2041d1 15 ((memLoad s.ram (s.g 5 + 0xffffffffffffffc8) 64))
  guard := fun s _ => Readable s (s.g 5 + 0xffffffffffffffc8) 8
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 5 (.d8 0xc8)).addr (stage r k) 0x2041d1 = s.g 5 + 0xffffffffffffffc8 := by
      change reg (stage r k) 5 + 0xffffffffffffffc8 = _
      exact (by rw [u.regs])
    have rd := (u.backed g).busData
    rw [←addr] at rd
    obtain ⟨t,edge,e⟩ := plain h 0x2041d1
      (mov_r64_m64_effect_step_data 0x2041cd 0x4c (by decide) 7 (.base 5 (.d8 0xc8)) (by decide) (by decide) (by decide))
      (mov_r64_m64_effect_exact_data 0x2041cd 0x4c (by decide) 7 (.base 5 (.d8 0xc8)) (by decide) (by decide) (by decide))
      ⟨h.pc,rd.limit,rd⟩ b2041cd rfl rfl
    have z : Changed r k root 0x2041d1 15 ((memLoad (stage r k).external ((AddrMode.base 5 (.d8 0xc8)).addr (stage r k) 0x2041d1) 64)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 15,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [Backed.load (n := 64) rd,stage_ram,addr,u.load 64 g])

def i2041d1 : Site where
  pc := 0x2041d1
  step := fun s => s.set 0x2041d5 1 ((memLoad s.ram (s.g 5 + 0xffffffffffffffb8) 64))
  guard := fun s _ => Readable s (s.g 5 + 0xffffffffffffffb8) 8
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 5 (.d8 0xb8)).addr (stage r k) 0x2041d5 = s.g 5 + 0xffffffffffffffb8 := by
      change reg (stage r k) 5 + 0xffffffffffffffb8 = _
      exact (by rw [u.regs])
    have rd := (u.backed g).busData
    rw [←addr] at rd
    obtain ⟨t,edge,e⟩ := plain h 0x2041d5
      (mov_r64_m64_effect_step_data 0x2041d1 0x48 (by decide) 1 (.base 5 (.d8 0xb8)) (by decide) (by decide) (by decide))
      (mov_r64_m64_effect_exact_data 0x2041d1 0x48 (by decide) 1 (.base 5 (.d8 0xb8)) (by decide) (by decide) (by decide))
      ⟨h.pc,rd.limit,rd⟩ b2041d1 rfl rfl
    have z : Changed r k root 0x2041d5 1 ((memLoad (stage r k).external ((AddrMode.base 5 (.d8 0xb8)).addr (stage r k) 0x2041d5) 64)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [Backed.load (n := 64) rd,stage_ram,addr,u.load 64 g])

def i2041d5 : Site where
  pc := 0x2041d5
  step := fun s => (s.go 0x2041d8).signal 4 (((((s.g 11).setWidth 8) &&& ((s.g 11).setWidth 8)) == 0))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x2041d8
      (test_r8_r8_rex_effect_step 0x2041d5 0x45 0xdb (by decide) (by decide))
      (test_r8_r8_rex_effect_exact 0x2041d5 0x45 0xdb (by decide) (by decide))
      h.pc b2041d5 rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    have f : (flags t).ZF = ((((reg (stage r k) 11).setWidth 8) &&& ((reg (stage r k) 11).setWidth 8)) == 0) := e.flags.2.2.2.1
    refine signal (u.keep z) ?_
    rw [cc,(Fetched.result edge o).next o]
    change (flags t).ZF = _
    rw [f]
    exact (by rw [u.regs])

def i2041d8 : Site where
  pc := 0x2041d8
  step := fun s => s.go (if s.bit then 0x2041a8 else 0x2041da)
  guard := fun s _ => s.test = 4
  sound := by
    intro r k root P s o h map u g
    exact u.keep (cond8 o h 4 0xce s.bit (u.cond g (by decide)) b2041d8 (by decide))

def i2041da : Site where
  pc := 0x2041da
  step := fun s => s.set 0x2041dd 0 ((((s.g 8).setWidth 32)).setWidth 64)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x2041dd
      (mov_r32_r32_rex_effect_step 0x2041da 0x44 0xc0 (by decide) (by decide))
      (mov_r32_r32_rex_effect_exact 0x2041da 0x44 0xc0 (by decide) (by decide))
      h.pc b2041da rfl rfl
    have z : Changed r k root 0x2041dd 0 ((((reg (stage r k) 8).setWidth 32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i2041dd : Site where
  pc := 0x2041dd
  step := fun s => (s.go 0x2041df).signal 4 (((((s.g 2).setWidth 8) &&& ((s.g 2).setWidth 8)) == 0))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x2041df
      (test_r8_r8_effect_step 0x2041dd 0xd2 (by decide) (by decide) (by decide))
      (test_r8_r8_effect_exact 0x2041dd 0xd2 (by decide) (by decide) (by decide))
      h.pc b2041dd rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    have f : (flags t).ZF = ((((reg (stage r k) 2).setWidth 8) &&& ((reg (stage r k) 2).setWidth 8)) == 0) := e.flags.2.2.2.1
    refine signal (u.keep z) ?_
    rw [cc,(Fetched.result edge o).next o]
    change (flags t).ZF = _
    rw [f]
    exact (by rw [u.regs])

def i2041df : Site where
  pc := 0x2041df
  step := fun s => s.go (if (!s.bit) then 0x2041f3 else 0x2041e1)
  guard := fun s _ => s.test = 4
  sound := by
    intro r k root P s o h map u g
    exact u.keep (cond8 o h 5 0x12 (!s.bit) (u.ne g) b2041df (by decide))

def i2041e1 : Site where
  pc := 0x2041e1
  step := fun s => s.write 0x2041e4 (s.g 3 + 0x0) (0x0#8)
  guard := fun s P => WritableBytes s (s.g 3 + 0x0) 1 P
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 3 .none).addr (stage r k) 0x2041e4 = s.g 3 + 0x0 := by
      change reg (stage r k) 3 + 0x0 = _
      exact (by rw [u.regs])
    have wr := u.writeOk g
    rw [←stage_ram,←addr] at wr
    obtain ⟨t,st⟩ := store h 0x2041e4 (0x0#8) wr
      (mov_m8_imm8_effect_step_data 0x2041e1 (.base 3 .none) (by decide) (by decide) (by decide) 0x0)
      (mov_m8_imm8_effect_exact_data 0x2041e1 (.base 3 .none) (by decide) (by decide) (by decide) 0x0)
      ⟨h.pc,wr.valid root⟩ b2041e1 (by exact Lift.applyWrites_mem_external _ _ _) rfl
      (by intro j; simp [movM8Imm8Effect])
    rw [addr] at st
    exact u.store g o h.covered st (rfl)

def i2041e4 : Site where
  pc := 0x2041e4
  step := fun s => s.set 0x2041e6 0 ((((s.g 1).setWidth 32)).setWidth 64)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x2041e6
      (mov_r32_r32_effect_step 0x2041e4 0xc8 (by decide))
      (mov_r32_r32_effect_exact 0x2041e4 0xc8 (by decide))
      h.pc b2041e4 rfl rfl
    have z : Changed r k root 0x2041e6 0 ((((reg (stage r k) 1).setWidth 32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i2041e6 : Site where
  pc := 0x2041e6
  step := fun s => s.set 0x2041ed 0 (BitVec.ofInt 64 ((s.g 0).toInt * (0x2068#64).toInt))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x2041ed
      (imul_r64_r64_imm32_effect_step 0x2041e6 0x48 (by decide) 0xc0 (by decide) 0x2068)
      (imul_r64_r64_imm32_effect_exact 0x2041e6 0x48 (by decide) 0xc0 (by decide) 0x2068)
      h.pc b2041e6 rfl rfl
    have z : Changed r k root 0x2041ed 0 (BitVec.ofInt 64 ((reg (stage r k) 0).toInt * (0x2068#64).toInt)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i2041ed : Site where
  pc := 0x2041ed
  step := fun s => s.set 0x2041f3 0 (((memLoad s.ram (s.g 0 + 0x222af8) 32)).setWidth 64)
  guard := fun s _ => Readable s (s.g 0 + 0x222af8) 4
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 0 (.d32 0x222af8)).addr (stage r k) 0x2041f3 = s.g 0 + 0x222af8 := by
      change reg (stage r k) 0 + 0x222af8 = _
      exact (by rw [u.regs])
    have rd := (u.backed g).busData
    rw [←addr] at rd
    obtain ⟨t,edge,e⟩ := plain h 0x2041f3
      (mov_r32_m32_low_effect_step_data 0x2041ed 0 (.base 0 (.d32 0x222af8)) (by decide) (by decide) (by decide))
      (mov_r32_m32_low_effect_exact_data 0x2041ed 0 (.base 0 (.d32 0x222af8)) (by decide) (by decide) (by decide))
      ⟨h.pc,rd.limit,rd⟩ b2041ed rfl rfl
    have z : Changed r k root 0x2041f3 0 (((memLoad (stage r k).external ((AddrMode.base 0 (.d32 0x222af8)).addr (stage r k) 0x2041f3) 32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [Backed.load (n := 32) rd,stage_ram,addr,u.load 32 g])

def i2041f3 : Site where
  pc := 0x2041f3
  step := fun s => s.write 0x2041f6 (s.g 15 + 0x0) ((s.g 0).setWidth 32)
  guard := fun s P => WritableBytes s (s.g 15 + 0x0) 4 P
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 15 .none).addr (stage r k) 0x2041f6 = s.g 15 + 0x0 := by
      change reg (stage r k) 15 + 0x0 = _
      exact (by rw [u.regs])
    have wr := u.writeOk g
    rw [←stage_ram,←addr] at wr
    obtain ⟨t,st⟩ := store h 0x2041f6 ((reg (stage r k) 0).setWidth 32) wr
      (mov_m32_r32_effect_step_data 0x2041f3 0x41 (by decide) 0 (.base 15 .none) (by decide) (by decide) (by decide))
      (mov_m32_r32_effect_exact_data 0x2041f3 0x41 (by decide) 0 (.base 15 .none) (by decide) (by decide) (by decide))
      ⟨h.pc,wr.valid root⟩ b2041f3 (by exact Lift.applyWrites_mem_external _ _ _) rfl
      (by intro j; simp [movM32R32Effect])
    rw [addr] at st
    exact u.store g o h.covered st (by rw [u.regs])

def i2041f6 : Site where
  pc := 0x2041f6
  step := fun s => s.write 0x2041f9 (s.g 14 + 0x0) ((s.g 1).setWidth 32)
  guard := fun s P => WritableBytes s (s.g 14 + 0x0) 4 P
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 14 .none).addr (stage r k) 0x2041f9 = s.g 14 + 0x0 := by
      change reg (stage r k) 14 + 0x0 = _
      exact (by rw [u.regs])
    have wr := u.writeOk g
    rw [←stage_ram,←addr] at wr
    obtain ⟨t,st⟩ := store h 0x2041f9 ((reg (stage r k) 1).setWidth 32) wr
      (mov_m32_r32_effect_step_data 0x2041f6 0x41 (by decide) 1 (.base 14 .none) (by decide) (by decide) (by decide))
      (mov_m32_r32_effect_exact_data 0x2041f6 0x41 (by decide) 1 (.base 14 .none) (by decide) (by decide) (by decide))
      ⟨h.pc,wr.valid root⟩ b2041f6 (by exact Lift.applyWrites_mem_external _ _ _) rfl
      (by intro j; simp [movM32R32Effect])
    rw [addr] at st
    exact u.store g o h.covered st (by rw [u.regs])

def i2041f9 : Site where
  pc := 0x2041f9
  step := fun s => s.set 0x2041fb 0 ((((s.g 0).setWidth 32) ^^^ ((s.g 0).setWidth 32)).setWidth 64)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x2041fb
      (xor_r32_r32_effect_step 0x2041f9 0xc0 (by decide))
      (xor_r32_r32_effect_exact 0x2041f9 0xc0 (by decide))
      h.pc b2041f9 rfl rfl
    have z : Changed r k root 0x2041fb 0 ((((reg (stage r k) 0).setWidth 32) ^^^ ((reg (stage r k) 0).setWidth 32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i2041fb : Site where
  pc := 0x2041fb
  step := fun s => s.go 0x203f8d
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    exact u.keep (jump32 o h 0xfffffd8d b2041fb (by decide))

def i204200 : Site where
  pc := 0x204200
  step := fun s => s.set 0x204202 2 ((((s.g 2).setWidth 32) ^^^ ((s.g 2).setWidth 32)).setWidth 64)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204202
      (xor_r32_r32_effect_step 0x204200 0xd2 (by decide))
      (xor_r32_r32_effect_exact 0x204200 0xd2 (by decide))
      h.pc b204200 rfl rfl
    have z : Changed r k root 0x204202 2 ((((reg (stage r k) 2).setWidth 32) ^^^ ((reg (stage r k) 2).setWidth 32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 2,.flags,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i204202 : Site where
  pc := 0x204202
  step := fun s => s.set 0x204205 1 ((((s.g 8).setWidth 32)).setWidth 64)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204205
      (mov_r32_r32_rex_effect_step 0x204202 0x44 0xc1 (by decide) (by decide))
      (mov_r32_r32_rex_effect_exact 0x204202 0x44 0xc1 (by decide) (by decide))
      h.pc b204202 rfl rfl
    have z : Changed r k root 0x204205 1 ((((reg (stage r k) 8).setWidth 32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i204205 : Site where
  pc := 0x204205
  step := fun s => (s.go 0x204208).signal 4 (((((s.g 11).setWidth 8) &&& ((s.g 11).setWidth 8)) == 0))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204208
      (test_r8_r8_rex_effect_step 0x204205 0x45 0xdb (by decide) (by decide))
      (test_r8_r8_rex_effect_exact 0x204205 0x45 0xdb (by decide) (by decide))
      h.pc b204205 rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    have f : (flags t).ZF = ((((reg (stage r k) 11).setWidth 8) &&& ((reg (stage r k) 11).setWidth 8)) == 0) := e.flags.2.2.2.1
    refine signal (u.keep z) ?_
    rw [cc,(Fetched.result edge o).next o]
    change (flags t).ZF = _
    rw [f]
    exact (by rw [u.regs])

def i204208 : Site where
  pc := 0x204208
  step := fun s => s.go (if s.bit then 0x2041a8 else 0x20420a)
  guard := fun s _ => s.test = 4
  sound := by
    intro r k root P s o h map u g
    exact u.keep (cond8 o h 4 0x9e s.bit (u.cond g (by decide)) b204208 (by decide))

def i20420a : Site where
  pc := 0x20420a
  step := fun s => s.go 0x2041da
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    exact u.keep (jump8 o h 0xce b20420a (by decide))

def i20420c : Site where
  pc := 0x20420c
  step := fun s => s.set 0x204212 1 (((memLoad s.ram (s.g 1 + 0x222af8) 32)).setWidth 64)
  guard := fun s _ => Readable s (s.g 1 + 0x222af8) 4
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 1 (.d32 0x222af8)).addr (stage r k) 0x204212 = s.g 1 + 0x222af8 := by
      change reg (stage r k) 1 + 0x222af8 = _
      exact (by rw [u.regs])
    have rd := (u.backed g).busData
    rw [←addr] at rd
    obtain ⟨t,edge,e⟩ := plain h 0x204212
      (mov_r32_m32_low_effect_step_data 0x20420c 1 (.base 1 (.d32 0x222af8)) (by decide) (by decide) (by decide))
      (mov_r32_m32_low_effect_exact_data 0x20420c 1 (.base 1 (.d32 0x222af8)) (by decide) (by decide) (by decide))
      ⟨h.pc,rd.limit,rd⟩ b20420c rfl rfl
    have z : Changed r k root 0x204212 1 (((memLoad (stage r k).external ((AddrMode.base 1 (.d32 0x222af8)).addr (stage r k) 0x204212) 32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [Backed.load (n := 32) rd,stage_ram,addr,u.load 32 g])

def i204212 : Site where
  pc := 0x204212
  step := fun s => s.set 0x204214 2 ((((s.g 2).setWidth 32) ^^^ ((s.g 2).setWidth 32)).setWidth 64)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204214
      (xor_r32_r32_effect_step 0x204212 0xd2 (by decide))
      (xor_r32_r32_effect_exact 0x204212 0xd2 (by decide))
      h.pc b204212 rfl rfl
    have z : Changed r k root 0x204214 2 ((((reg (stage r k) 2).setWidth 32) ^^^ ((reg (stage r k) 2).setWidth 32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 2,.flags,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i204214 : Site where
  pc := 0x204214
  step := fun s => (s.go 0x204217).signal 4 (((((s.g 11).setWidth 8) &&& ((s.g 11).setWidth 8)) == 0))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204217
      (test_r8_r8_rex_effect_step 0x204214 0x45 0xdb (by decide) (by decide))
      (test_r8_r8_rex_effect_exact 0x204214 0x45 0xdb (by decide) (by decide))
      h.pc b204214 rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    have f : (flags t).ZF = ((((reg (stage r k) 11).setWidth 8) &&& ((reg (stage r k) 11).setWidth 8)) == 0) := e.flags.2.2.2.1
    refine signal (u.keep z) ?_
    rw [cc,(Fetched.result edge o).next o]
    change (flags t).ZF = _
    rw [f]
    exact (by rw [u.regs])

def i204217 : Site where
  pc := 0x204217
  step := fun s => s.go (if (!s.bit) then 0x2041da else 0x204219)
  guard := fun s _ => s.test = 4
  sound := by
    intro r k root P s o h map u g
    exact u.keep (cond8 o h 5 0xc1 (!s.bit) (u.ne g) b204217 (by decide))

def i204219 : Site where
  pc := 0x204219
  step := fun s => s.go 0x2041a8
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    exact u.keep (jump8 o h 0x8d b204219 (by decide))

def i20421b : Site where
  pc := 0x20421b
  step := fun s => s.set 0x20421e 0 ((((s.g 8).setWidth 32)).setWidth 64)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x20421e
      (mov_r32_r32_rex_effect_step 0x20421b 0x44 0xc0 (by decide) (by decide))
      (mov_r32_r32_rex_effect_exact 0x20421b 0x44 0xc0 (by decide) (by decide))
      h.pc b20421b rfl rfl
    have z : Changed r k root 0x20421e 0 ((((reg (stage r k) 8).setWidth 32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i20421e : Site where
  pc := 0x20421e
  step := fun s => s.set 0x204225 0 (BitVec.ofInt 64 ((s.g 0).toInt * (0x2068#64).toInt))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204225
      (imul_r64_r64_imm32_effect_step 0x20421e 0x48 (by decide) 0xc0 (by decide) 0x2068)
      (imul_r64_r64_imm32_effect_exact 0x20421e 0x48 (by decide) 0xc0 (by decide) 0x2068)
      h.pc b20421e rfl rfl
    have z : Changed r k root 0x204225 0 (BitVec.ofInt 64 ((reg (stage r k) 0).toInt * (0x2068#64).toInt)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i204225 : Site where
  pc := 0x204225
  step := fun s => s.set 0x20422b 0 (((memLoad s.ram (s.g 0 + 0x222af8) 32)).setWidth 64)
  guard := fun s _ => Readable s (s.g 0 + 0x222af8) 4
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 0 (.d32 0x222af8)).addr (stage r k) 0x20422b = s.g 0 + 0x222af8 := by
      change reg (stage r k) 0 + 0x222af8 = _
      exact (by rw [u.regs])
    have rd := (u.backed g).busData
    rw [←addr] at rd
    obtain ⟨t,edge,e⟩ := plain h 0x20422b
      (mov_r32_m32_low_effect_step_data 0x204225 0 (.base 0 (.d32 0x222af8)) (by decide) (by decide) (by decide))
      (mov_r32_m32_low_effect_exact_data 0x204225 0 (.base 0 (.d32 0x222af8)) (by decide) (by decide) (by decide))
      ⟨h.pc,rd.limit,rd⟩ b204225 rfl rfl
    have z : Changed r k root 0x20422b 0 (((memLoad (stage r k).external ((AddrMode.base 0 (.d32 0x222af8)).addr (stage r k) 0x20422b) 32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [Backed.load (n := 32) rd,stage_ram,addr,u.load 32 g])

def i20422b : Site where
  pc := 0x20422b
  step := fun s => s.write 0x20422e (s.g 15 + 0x0) ((s.g 0).setWidth 32)
  guard := fun s P => WritableBytes s (s.g 15 + 0x0) 4 P
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 15 .none).addr (stage r k) 0x20422e = s.g 15 + 0x0 := by
      change reg (stage r k) 15 + 0x0 = _
      exact (by rw [u.regs])
    have wr := u.writeOk g
    rw [←stage_ram,←addr] at wr
    obtain ⟨t,st⟩ := store h 0x20422e ((reg (stage r k) 0).setWidth 32) wr
      (mov_m32_r32_effect_step_data 0x20422b 0x41 (by decide) 0 (.base 15 .none) (by decide) (by decide) (by decide))
      (mov_m32_r32_effect_exact_data 0x20422b 0x41 (by decide) 0 (.base 15 .none) (by decide) (by decide) (by decide))
      ⟨h.pc,wr.valid root⟩ b20422b (by exact Lift.applyWrites_mem_external _ _ _) rfl
      (by intro j; simp [movM32R32Effect])
    rw [addr] at st
    exact u.store g o h.covered st (by rw [u.regs])

def i20422e : Site where
  pc := 0x20422e
  step := fun s => s.write 0x204231 (s.g 14 + 0x0) ((s.g 8).setWidth 32)
  guard := fun s P => WritableBytes s (s.g 14 + 0x0) 4 P
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 14 .none).addr (stage r k) 0x204231 = s.g 14 + 0x0 := by
      change reg (stage r k) 14 + 0x0 = _
      exact (by rw [u.regs])
    have wr := u.writeOk g
    rw [←stage_ram,←addr] at wr
    obtain ⟨t,st⟩ := store h 0x204231 ((reg (stage r k) 8).setWidth 32) wr
      (mov_m32_r32_effect_step_data 0x20422e 0x45 (by decide) 0 (.base 14 .none) (by decide) (by decide) (by decide))
      (mov_m32_r32_effect_exact_data 0x20422e 0x45 (by decide) 0 (.base 14 .none) (by decide) (by decide) (by decide))
      ⟨h.pc,wr.valid root⟩ b20422e (by exact Lift.applyWrites_mem_external _ _ _) rfl
      (by intro j; simp [movM32R32Effect])
    rw [addr] at st
    exact u.store g o h.covered st (by rw [u.regs])

def i204231 : Site where
  pc := 0x204231
  step := fun s => s.write 0x204234 (s.g 3 + 0x0) (0x0#8)
  guard := fun s P => WritableBytes s (s.g 3 + 0x0) 1 P
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 3 .none).addr (stage r k) 0x204234 = s.g 3 + 0x0 := by
      change reg (stage r k) 3 + 0x0 = _
      exact (by rw [u.regs])
    have wr := u.writeOk g
    rw [←stage_ram,←addr] at wr
    obtain ⟨t,st⟩ := store h 0x204234 (0x0#8) wr
      (mov_m8_imm8_effect_step_data 0x204231 (.base 3 .none) (by decide) (by decide) (by decide) 0x0)
      (mov_m8_imm8_effect_exact_data 0x204231 (.base 3 .none) (by decide) (by decide) (by decide) 0x0)
      ⟨h.pc,wr.valid root⟩ b204231 (by exact Lift.applyWrites_mem_external _ _ _) rfl
      (by intro j; simp [movM8Imm8Effect])
    rw [addr] at st
    exact u.store g o h.covered st (rfl)

def i204234 : Site where
  pc := 0x204234
  step := fun s => s.set 0x204236 0 ((((s.g 0).setWidth 32) ^^^ ((s.g 0).setWidth 32)).setWidth 64)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204236
      (xor_r32_r32_effect_step 0x204234 0xc0 (by decide))
      (xor_r32_r32_effect_exact 0x204234 0xc0 (by decide))
      h.pc b204234 rfl rfl
    have z : Changed r k root 0x204236 0 ((((reg (stage r k) 0).setWidth 32) ^^^ ((reg (stage r k) 0).setWidth 32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i204236 : Site where
  pc := 0x204236
  step := fun s => s.go 0x20423f
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    exact u.keep (jump8 o h 0x7 b204236 (by decide))

def i20423f : Site where
  pc := 0x20423f
  step := fun s => s.set 0x204243 4 ((s.g 4) + (0x38#64))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204243
      (add_r64_imm8_effect_step 0x20423f 0x48 0xc4 0x38 (by decide) (by decide) (by decide))
      (add_r64_imm8_effect_exact 0x20423f 0x48 0xc4 0x38 (by decide) (by decide) (by decide))
      h.pc b20423f rfl rfl
    have z : Changed r k root 0x204243 4 ((reg (stage r k) 4) + (0x38#64)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 4,.flags,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i205010 : Site where
  pc := 0x205010
  step := fun s => s.push 0x205011 (s.g 5)
  guard := fun s P => StackSlot s P
  sound := by
    intro r k root P s o h map u g
    exact u.push g (Low.push o h (by rw [u.regs]) (u.cell g.cell) 0x55 (by unfold PushOpcode; decide) b205010) (u.regs _)

def i205011 : Site where
  pc := 0x205011
  step := fun s => s.set 0x205014 5 ((s.g 4))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x205014
      (mov_r64_r64_effect_step 0x205011 0x48 0xe5 (by decide) (by decide))
      (mov_r64_r64_effect_exact 0x205011 0x48 0xe5 (by decide) (by decide))
      h.pc b205011 rfl rfl
    have z : Changed r k root 0x205014 5 ((reg (stage r k) 4)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 5,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i205014 : Site where
  pc := 0x205014
  step := fun s => s.push 0x205016 (s.g 14)
  guard := fun s P => StackSlot s P
  sound := by
    intro r k root P s o h map u g
    exact u.push g (Low.pushHi o h (by rw [u.regs]) (u.cell g.cell) 0x56 (by unfold PushOpcode; decide) b205014) (u.regs _)

def i205016 : Site where
  pc := 0x205016
  step := fun s => s.push 0x205017 (s.g 3)
  guard := fun s P => StackSlot s P
  sound := by
    intro r k root P s o h map u g
    exact u.push g (Low.push o h (by rw [u.regs]) (u.cell g.cell) 0x53 (by unfold PushOpcode; decide) b205016) (u.regs _)

def i205017 : Site where
  pc := 0x205017
  step := fun s => s.set 0x20501b 4 ((s.g 4) - (0x10#64))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x20501b
      (sub_r64_imm8_effect_step 0x205017 0x48 0xec 0x10 (by decide) (by decide) (by decide))
      (sub_r64_imm8_effect_exact 0x205017 0x48 0xec 0x10 (by decide) (by decide) (by decide))
      h.pc b205017 rfl rfl
    have z : Changed r k root 0x20501b 4 ((reg (stage r k) 4) - (0x10#64)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 4,.flags,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i20501b : Site where
  pc := 0x20501b
  step := fun s => s.set 0x20501e 3 ((s.g 2))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x20501e
      (mov_r64_r64_effect_step 0x20501b 0x48 0xd3 (by decide) (by decide))
      (mov_r64_r64_effect_exact 0x20501b 0x48 0xd3 (by decide) (by decide))
      h.pc b20501b rfl rfl
    have z : Changed r k root 0x20501e 3 ((reg (stage r k) 2)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 3,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i20501e : Site where
  pc := 0x20501e
  step := fun s => s.set 0x205021 14 ((s.g 7))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x205021
      (mov_r64_r64_effect_step 0x20501e 0x49 0xfe (by decide) (by decide))
      (mov_r64_r64_effect_exact 0x20501e 0x49 0xfe (by decide) (by decide))
      h.pc b20501e rfl rfl
    have z : Changed r k root 0x205021 14 ((reg (stage r k) 7)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 14,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i205021 : Site where
  pc := 0x205021
  step := fun s => s.set 0x205025 1 ((s.g 5 + 0xffffffffffffffe8))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x205025
      (lea_r64_effect_step 0x205021 0x48 (by decide) 1 (.base 5 (.d8 0xe8)) (by decide) (by decide) (by decide))
      (lea_r64_effect_exact 0x205021 0x48 (by decide) 1 (.base 5 (.d8 0xe8)) (by decide) (by decide) (by decide))
      h.pc b205021 rfl rfl
    have z : Changed r k root 0x205025 1 ((reg (stage r k) 5 + 0xffffffffffffffe8)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i205025 : Site where
  pc := 0x205025
  step := fun s => s.set 0x205029 8 ((s.g 5 + 0xffffffffffffffec))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x205029
      (lea_r64_effect_step 0x205025 0x4c (by decide) 0 (.base 5 (.d8 0xec)) (by decide) (by decide) (by decide))
      (lea_r64_effect_exact 0x205025 0x4c (by decide) 0 (.base 5 (.d8 0xec)) (by decide) (by decide) (by decide))
      h.pc b205025 rfl rfl
    have z : Changed r k root 0x205029 8 ((reg (stage r k) 5 + 0xffffffffffffffec)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 8,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i205029 : Site where
  pc := 0x205029
  step := fun s => s.set 0x20502e 2 (((0x629300#32)).setWidth 64)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x20502e
      (mov_r32_imm32_effect_step 0x205029 0xba (by unfold MovImmOpcode; decide) 0x629300)
      (mov_r32_imm32_effect_exact 0x205029 0xba (by unfold MovImmOpcode; decide) 0x629300)
      h.pc b205029 rfl rfl
    have z : Changed r k root 0x20502e 2 (((0x629300#32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl)
    exact u.change z (rfl)

def i20502e : Site where
  pc := 0x20502e
  step := fun s => s.set 0x205034 9 (((0x629400#32)).setWidth 64)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x205034
      (mov_r32_imm32_rex_effect_step 0x20502e 0x41 0xb9 (by decide) (by unfold MovImmOpcode; decide) 0x629400)
      (mov_r32_imm32_rex_effect_exact 0x20502e 0x41 0xb9 (by decide) (by unfold MovImmOpcode; decide) 0x629400)
      h.pc b20502e rfl rfl
    have z : Changed r k root 0x205034 9 (((0x629400#32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 9,.rip]; simp; exact ne) rfl)
    exact u.change z (rfl)

def i205034 : Site where
  pc := 0x205034
  step := fun s => s.push 0x203f10 0x205039
  guard := fun s P => StackSlot s P
  sound := by
    intro r k root P s o h map u g
    exact u.push g (call o h (by rw [u.regs]) (u.cell g.cell) 0xffffeed7 b205034 (by decide)) rfl

def i205039 : Site where
  pc := 0x205039
  step := fun s => (s.go 0x20503c).signal 4 ((((s.g 0) &&& (s.g 0)) == 0))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x20503c
      (test_r64_r64_effect_step 0x205039 0x48 0xc0 (by decide) (by decide))
      (test_r64_r64_effect_exact 0x205039 0x48 0xc0 (by decide) (by decide))
      h.pc b205039 rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    have f : (flags t).ZF = (((reg (stage r k) 0) &&& (reg (stage r k) 0)) == 0) := e.flags.2.2.2.1
    refine signal (u.keep z) ?_
    rw [cc,(Fetched.result edge o).next o]
    change (flags t).ZF = _
    rw [f]
    exact (by rw [u.regs])

def i20503c : Site where
  pc := 0x20503c
  step := fun s => s.go (if s.bit then 0x205047 else 0x20503e)
  guard := fun s _ => s.test = 4
  sound := by
    intro r k root P s o h map u g
    exact u.keep (cond8 o h 4 0x9 s.bit (u.cond g (by decide)) b20503c (by decide))

def i20503e : Site where
  pc := 0x20503e
  step := fun s => s.set 0x205042 4 ((s.g 4) + (0x10#64))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x205042
      (add_r64_imm8_effect_step 0x20503e 0x48 0xc4 0x10 (by decide) (by decide) (by decide))
      (add_r64_imm8_effect_exact 0x20503e 0x48 0xc4 0x10 (by decide) (by decide) (by decide))
      h.pc b20503e rfl rfl
    have z : Changed r k root 0x205042 4 ((reg (stage r k) 4) + (0x10#64)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 4,.flags,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i205042 : Site where
  pc := 0x205042
  step := fun s => s.pop 0x205043 3
  guard := fun s _ => Cell s.ram (s.g 4)
  sound := by
    intro r k root P s o h map u g
    exact u.pop (Low.pop o h (u.regs 4) (u.top g) 0x5b (by unfold PopOpcode; decide) (by decide) b205042)

def i205043 : Site where
  pc := 0x205043
  step := fun s => s.pop 0x205045 14
  guard := fun s _ => Cell s.ram (s.g 4)
  sound := by
    intro r k root P s o h map u g
    exact u.pop (Low.popHi o h (u.regs 4) (u.top g) 0x5e (by unfold PopOpcode; decide) (by decide) b205043)

def i205045 : Site where
  pc := 0x205045
  step := fun s => s.pop 0x205046 5
  guard := fun s _ => Cell s.ram (s.g 4)
  sound := by
    intro r k root P s o h map u g
    exact u.pop (Low.pop o h (u.regs 4) (u.top g) 0x5d (by unfold PopOpcode; decide) (by decide) b205045)

def i205046 : Site where
  pc := 0x205046
  step := fun s => s.set (memLoad s.ram (s.g 4) 64) 4 (s.g 4 + 8)
  guard := fun s _ => Cell s.ram (s.g 4) ∧ (memLoad s.ram (s.g 4) 64).toNat < 2^32
  sound := by
    intro r k root P s o h map u g
    exact u.change (leave o h (u.regs 4) (u.top g.1) g.2 b205046) rfl

def i205047 : Site where
  pc := 0x205047
  step := fun s => s.set 0x20504a 1 (((memLoad s.ram (s.g 5 + 0xffffffffffffffec) 32)).setWidth 64)
  guard := fun s _ => Readable s (s.g 5 + 0xffffffffffffffec) 4
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 5 (.d8 0xec)).addr (stage r k) 0x20504a = s.g 5 + 0xffffffffffffffec := by
      change reg (stage r k) 5 + 0xffffffffffffffec = _
      exact (by rw [u.regs])
    have rd := (u.backed g).busData
    rw [←addr] at rd
    obtain ⟨t,edge,e⟩ := plain h 0x20504a
      (mov_r32_m32_low_effect_step_data 0x205047 1 (.base 5 (.d8 0xec)) (by decide) (by decide) (by decide))
      (mov_r32_m32_low_effect_exact_data 0x205047 1 (.base 5 (.d8 0xec)) (by decide) (by decide) (by decide))
      ⟨h.pc,rd.limit,rd⟩ b205047 rfl rfl
    have z : Changed r k root 0x20504a 1 (((memLoad (stage r k).external ((AddrMode.base 5 (.d8 0xec)).addr (stage r k) 0x20504a) 32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [Backed.load (n := 32) rd,stage_ram,addr,u.load 32 g])

def i20504a : Site where
  pc := 0x20504a
  step := fun s => s.set 0x20504f 0 (((0xffffffff#32)).setWidth 64)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x20504f
      (mov_r32_imm32_effect_step 0x20504a 0xb8 (by unfold MovImmOpcode; decide) 0xffffffff)
      (mov_r32_imm32_effect_exact 0x20504a 0xb8 (by unfold MovImmOpcode; decide) 0xffffffff)
      h.pc b20504a rfl rfl
    have z : Changed r k root 0x20504f 0 (((0xffffffff#32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl)
    exact u.change z (rfl)

def i20504f : Site where
  pc := 0x20504f
  step := fun s => (s.go 0x205052).signal 4 (condHolds 4 (cmpSpec (s.g 1) (s.g 0)))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x205052
      (cmp_r64_r64_effect_step 0x20504f 0x48 0xc1 (by decide) (by decide))
      (cmp_r64_r64_effect_exact 0x20504f 0x48 0xc1 (by decide) (by decide))
      h.pc b20504f rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    have f : flags t = cmpSpec (reg (stage r k) 1) (reg (stage r k) 0) := exactFlags e.flags
    refine signal (u.keep z) ?_
    rw [cc,(Fetched.result edge o).next o]
    change condHolds 4 (flags t) = _
    rw [f]
    exact (by rw [u.regs,u.regs])

def i205052 : Site where
  pc := 0x205052
  step := fun s => s.go (if s.bit then 0x20509c else 0x205054)
  guard := fun s _ => s.test = 4
  sound := by
    intro r k root P s o h map u g
    exact u.keep (cond8 o h 4 0x48 s.bit (u.cond g (by decide)) b205052 (by decide))

def i205054 : Site where
  pc := 0x205054
  step := fun s => s.set 0x20505b 2 (BitVec.ofInt 64 ((s.g 1).toInt * (0x2068#64).toInt))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x20505b
      (imul_r64_r64_imm32_effect_step 0x205054 0x48 (by decide) 0xd1 (by decide) 0x2068)
      (imul_r64_r64_imm32_effect_exact 0x205054 0x48 (by decide) 0xd1 (by decide) 0x2068)
      h.pc b205054 rfl rfl
    have z : Changed r k root 0x20505b 2 (BitVec.ofInt 64 ((reg (stage r k) 1).toInt * (0x2068#64).toInt)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 2,.flags,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i20505b : Site where
  pc := 0x20505b
  step := fun s => s.set 0x205060 6 (((0xf000#32)).setWidth 64)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x205060
      (mov_r32_imm32_effect_step 0x20505b 0xbe (by unfold MovImmOpcode; decide) 0xf000)
      (mov_r32_imm32_effect_exact 0x20505b 0xbe (by unfold MovImmOpcode; decide) 0xf000)
      h.pc b20505b rfl rfl
    have z : Changed r k root 0x205060 6 (((0xf000#32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl)
    exact u.change z (rfl)

def i205060 : Site where
  pc := 0x205060
  step := fun s => s.set 0x205066 6 ((((s.g 6).setWidth 32) &&& (memLoad s.ram (s.g 2 + 0x222af0) 32)).setWidth 64)
  guard := fun s _ => Readable s (s.g 2 + 0x222af0) 4
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 2 (.d32 0x222af0)).addr (stage r k) 0x205066 = s.g 2 + 0x222af0 := by
      change reg (stage r k) 2 + 0x222af0 = _
      exact (by rw [u.regs])
    have rd := (u.backed g).busData
    rw [←addr] at rd
    obtain ⟨t,edge,e⟩ := plain h 0x205066
      (and_r32_m32_effect_step_data 0x205060 6 (.base 2 (.d32 0x222af0)) (by decide) (by decide) (by decide))
      (and_r32_m32_effect_exact_data 0x205060 6 (.base 2 (.d32 0x222af0)) (by decide) (by decide) (by decide))
      ⟨h.pc,rd.limit,rd⟩ b205060 rfl rfl
    have z : Changed r k root 0x205066 6 ((((reg (stage r k) 6).setWidth 32) &&& (memLoad (stage r k).external ((AddrMode.base 2 (.d32 0x222af0)).addr (stage r k) 0x205066) 32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 6,.flags,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [Backed.load (n := 32) rd,stage_ram,addr,u.load 32 g,u.regs])

def i205066 : Site where
  pc := 0x205066
  step := fun s => s.set 0x20506d 0 ((0xfffffffffffffff3#64))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x20506d
      (mov_r64_imm32_effect_step 0x205066 0x48 0xc0 (by decide) (by decide) (by decide) 0xfffffff3)
      (mov_r64_imm32_effect_exact 0x205066 0x48 0xc0 (by decide) (by decide) (by decide) 0xfffffff3)
      h.pc b205066 rfl rfl
    have z : Changed r k root 0x20506d 0 ((0xfffffffffffffff3#64)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl)
    exact u.change z (rfl)

def i20506d : Site where
  pc := 0x20506d
  step := fun s => (s.go 0x205073).signal 4 (condHolds 4 (cmpSpec ((s.g 6).setWidth 32) (0x8000#32)))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x205073
      (cmp_r32_imm32_effect_step 0x20506d 0xfe 0x8000 (by decide) (by decide))
      (cmp_r32_imm32_effect_exact 0x20506d 0xfe 0x8000 (by decide) (by decide))
      h.pc b20506d rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    have f : flags t = cmpSpec ((reg (stage r k) 6).setWidth 32) (0x8000#32) := exactFlags e.flags
    refine signal (u.keep z) ?_
    rw [cc,(Fetched.result edge o).next o]
    change condHolds 4 (flags t) = _
    rw [f]
    exact (by rw [u.regs])

def i205073 : Site where
  pc := 0x205073
  step := fun s => s.go (if (!s.bit) then 0x20503e else 0x205075)
  guard := fun s _ => s.test = 4
  sound := by
    intro r k root P s o h map u g
    exact u.keep (cond8 o h 5 0xc9 (!s.bit) (u.ne g) b205073 (by decide))

def i205075 : Site where
  pc := 0x205075
  step := fun s => s.set 0x20507b 6 (((memLoad s.ram (s.g 2 + 0x222af4) 32)).setWidth 64)
  guard := fun s _ => Readable s (s.g 2 + 0x222af4) 4
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 2 (.d32 0x222af4)).addr (stage r k) 0x20507b = s.g 2 + 0x222af4 := by
      change reg (stage r k) 2 + 0x222af4 = _
      exact (by rw [u.regs])
    have rd := (u.backed g).busData
    rw [←addr] at rd
    obtain ⟨t,edge,e⟩ := plain h 0x20507b
      (mov_r32_m32_low_effect_step_data 0x205075 6 (.base 2 (.d32 0x222af4)) (by decide) (by decide) (by decide))
      (mov_r32_m32_low_effect_exact_data 0x205075 6 (.base 2 (.d32 0x222af4)) (by decide) (by decide) (by decide))
      ⟨h.pc,rd.limit,rd⟩ b205075 rfl rfl
    have z : Changed r k root 0x20507b 6 (((memLoad (stage r k).external ((AddrMode.base 2 (.d32 0x222af4)).addr (stage r k) 0x20507b) 32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [Backed.load (n := 32) rd,stage_ram,addr,u.load 32 g])

def i20507b : Site where
  pc := 0x20507b
  step := fun s => s.set 0x205081 2 (((memLoad s.ram (s.g 2 + 0x222af0) 32)).setWidth 64)
  guard := fun s _ => Readable s (s.g 2 + 0x222af0) 4
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 2 (.d32 0x222af0)).addr (stage r k) 0x205081 = s.g 2 + 0x222af0 := by
      change reg (stage r k) 2 + 0x222af0 = _
      exact (by rw [u.regs])
    have rd := (u.backed g).busData
    rw [←addr] at rd
    obtain ⟨t,edge,e⟩ := plain h 0x205081
      (mov_r32_m32_low_effect_step_data 0x20507b 2 (.base 2 (.d32 0x222af0)) (by decide) (by decide) (by decide))
      (mov_r32_m32_low_effect_exact_data 0x20507b 2 (.base 2 (.d32 0x222af0)) (by decide) (by decide) (by decide))
      ⟨h.pc,rd.limit,rd⟩ b20507b rfl rfl
    have z : Changed r k root 0x205081 2 (((memLoad (stage r k).external ((AddrMode.base 2 (.d32 0x222af0)).addr (stage r k) 0x205081) 32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [Backed.load (n := 32) rd,stage_ram,addr,u.load 32 g])

def i205081 : Site where
  pc := 0x205081
  step := fun s => s.set 0x205083 7 ((((s.g 2).setWidth 32)).setWidth 64)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x205083
      (mov_r32_r32_effect_step 0x205081 0xd7 (by decide))
      (mov_r32_r32_effect_exact 0x205081 0xd7 (by decide))
      h.pc b205081 rfl rfl
    have z : Changed r k root 0x205083 7 ((((reg (stage r k) 2).setWidth 32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i205083 : Site where
  pc := 0x205083
  step := fun s => s.set 0x205086 7 ((((s.g 7).setWidth 32) >>> 6).setWidth 64)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x205086
      (shr_r32_imm8_effect_step 0x205083 0xef 0x6 (by decide) (by decide))
      (shr_r32_imm8_effect_exact 0x205083 0xef 0x6 (by decide) (by decide))
      h.pc b205083 rfl rfl
    have z : Changed r k root 0x205086 7 ((((reg (stage r k) 7).setWidth 32) >>> 6).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 7,.flags,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i205086 : Site where
  pc := 0x205086
  step := fun s => (s.go 0x20508d).signal 4 (condHolds 4 (cmpSpec ((s.g 6).setWidth 32) (memLoad s.ram (s.g 14 + 0x2bc) 32)))
  guard := fun s _ => Readable s (s.g 14 + 0x2bc) 4
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 14 (.d32 0x2bc)).addr (stage r k) 0x20508d = s.g 14 + 0x2bc := by
      change reg (stage r k) 14 + 0x2bc = _
      exact (by rw [u.regs])
    have rd := (u.backed g).busData
    rw [←addr] at rd
    obtain ⟨t,edge,e⟩ := plain h 0x20508d
      (cmp_r32_m32_rex_effect_step_data 0x205086 0x41 (by decide) 6 (.base 14 (.d32 0x2bc)) (by decide) (by decide) (by decide))
      (cmp_r32_m32_rex_effect_exact_data 0x205086 0x41 (by decide) 6 (.base 14 (.d32 0x2bc)) (by decide) (by decide) (by decide))
      ⟨h.pc,rd.limit,rd⟩ b205086 rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    have f : flags t = cmpSpec ((reg (stage r k) 6).setWidth 32) (memLoad (stage r k).external ((AddrMode.base 14 (.d32 0x2bc)).addr (stage r k) 0x20508d) 32) := exactFlags e.flags
    refine signal (u.keep z) ?_
    rw [cc,(Fetched.result edge o).next o]
    change condHolds 4 (flags t) = _
    rw [f]
    exact (by rw [Backed.load (n := 32) rd,stage_ram,addr,u.load 32 g,u.regs])

def i20508d : Site where
  pc := 0x20508d
  step := fun s => s.set 0x205090 7 ((if (!s.bit) then ((s.g 2).setWidth 32) else ((s.g 7).setWidth 32)).setWidth 64)
  guard := fun s _ => s.test = 4
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x205090
      (cmov_r32_r32_effect_step 0x20508d 5 0xfa (by decide) (!s.bit))
      (cmov_r32_r32_effect_exact 0x20508d 5 0xfa (by decide) (!s.bit))
      ⟨h.pc,(u.ne g)⟩ b20508d rfl rfl
    have z : Changed r k root 0x205090 7 ((if (!s.bit) then ((reg (stage r k) 2).setWidth 32) else ((reg (stage r k) 7).setWidth 32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs,u.regs])

def i205090 : Site where
  pc := 0x205090
  step := fun s => (s.go 0x205094).signal 4 (((((s.g 7).setWidth 8) &&& (0x1#8)) == 0))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x205094
      (test_r8_imm8_effect_step 0x205090 0x40 0xc7 0x1 (by decide) (by decide) (by decide))
      (test_r8_imm8_effect_exact 0x205090 0x40 0xc7 0x1 (by decide) (by decide) (by decide))
      h.pc b205090 rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    have f : (flags t).ZF = ((((reg (stage r k) 7).setWidth 8) &&& (0x1#8)) == 0) := e.flags.2.2.2.1
    refine signal (u.keep z) ?_
    rw [cc,(Fetched.result edge o).next o]
    change (flags t).ZF = _
    rw [f]
    exact (by rw [u.regs])

def i205094 : Site where
  pc := 0x205094
  step := fun s => s.go (if s.bit then 0x20503e else 0x205096)
  guard := fun s _ => s.test = 4
  sound := by
    intro r k root P s o h map u g
    exact u.keep (cond8 o h 4 0xa8 s.bit (u.cond g (by decide)) b205094 (by decide))

def i205096 : Site where
  pc := 0x205096
  step := fun s => s.write 0x205098 (s.g 3 + 0x0) ((s.g 1).setWidth 32)
  guard := fun s P => WritableBytes s (s.g 3 + 0x0) 4 P
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 3 .none).addr (stage r k) 0x205098 = s.g 3 + 0x0 := by
      change reg (stage r k) 3 + 0x0 = _
      exact (by rw [u.regs])
    have wr := u.writeOk g
    rw [←stage_ram,←addr] at wr
    obtain ⟨t,st⟩ := store h 0x205098 ((reg (stage r k) 1).setWidth 32) wr
      (mov_m32_r32_low_effect_step_data 0x205096 1 (.base 3 .none) (by decide) (by decide) (by decide))
      (mov_m32_r32_low_effect_exact_data 0x205096 1 (.base 3 .none) (by decide) (by decide) (by decide))
      ⟨h.pc,wr.valid root⟩ b205096 (by exact Lift.applyWrites_mem_external _ _ _) rfl
      (by intro j; simp [movM32R32LowEffect])
    rw [addr] at st
    exact u.store g o h.covered st (by rw [u.regs])

def i205098 : Site where
  pc := 0x205098
  step := fun s => s.set 0x20509a 0 ((((s.g 0).setWidth 32) ^^^ ((s.g 0).setWidth 32)).setWidth 64)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x20509a
      (xor_r32_r32_effect_step 0x205098 0xc0 (by decide))
      (xor_r32_r32_effect_exact 0x205098 0xc0 (by decide))
      h.pc b205098 rfl rfl
    have z : Changed r k root 0x20509a 0 ((((reg (stage r k) 0).setWidth 32) ^^^ ((reg (stage r k) 0).setWidth 32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i20509a : Site where
  pc := 0x20509a
  step := fun s => s.go 0x20503e
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    exact u.keep (jump8 o h 0xa2 b20509a (by decide))

def i20509c : Site where
  pc := 0x20509c
  step := fun s => s.set 0x2050a3 0 ((0xfffffffffffffffe#64))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x2050a3
      (mov_r64_imm32_effect_step 0x20509c 0x48 0xc0 (by decide) (by decide) (by decide) 0xfffffffe)
      (mov_r64_imm32_effect_exact 0x20509c 0x48 0xc0 (by decide) (by decide) (by decide) 0xfffffffe)
      h.pc b20509c rfl rfl
    have z : Changed r k root 0x2050a3 0 ((0xfffffffffffffffe#64)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl)
    exact u.change z (rfl)

def i2050a3 : Site where
  pc := 0x2050a3
  step := fun s => s.go 0x20503e
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    exact u.keep (jump8 o h 0x99 b2050a3 (by decide))

def i207020 : Site where
  pc := 0x207020
  step := fun s => s.push 0x207021 (s.g 5)
  guard := fun s P => StackSlot s P
  sound := by
    intro r k root P s o h map u g
    exact u.push g (Low.push o h (by rw [u.regs]) (u.cell g.cell) 0x55 (by unfold PushOpcode; decide) b207020) (u.regs _)

def i207021 : Site where
  pc := 0x207021
  step := fun s => s.set 0x207024 5 ((s.g 4))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x207024
      (mov_r64_r64_effect_step 0x207021 0x48 0xe5 (by decide) (by decide))
      (mov_r64_r64_effect_exact 0x207021 0x48 0xe5 (by decide) (by decide))
      h.pc b207021 rfl rfl
    have z : Changed r k root 0x207024 5 ((reg (stage r k) 4)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 5,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i207024 : Site where
  pc := 0x207024
  step := fun s => s.set 0x207026 0 ((((s.g 0).setWidth 32) ^^^ ((s.g 0).setWidth 32)).setWidth 64)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x207026
      (xor_r32_r32_effect_step 0x207024 0xc0 (by decide))
      (xor_r32_r32_effect_exact 0x207024 0xc0 (by decide))
      h.pc b207024 rfl rfl
    have z : Changed r k root 0x207026 0 ((((reg (stage r k) 0).setWidth 32) ^^^ ((reg (stage r k) 0).setWidth 32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i207026 : Site where
  pc := 0x207026
  step := fun s => s.set 0x207028 1 ((((s.g 1).setWidth 32) ^^^ ((s.g 1).setWidth 32)).setWidth 64)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x207028
      (xor_r32_r32_effect_step 0x207026 0xc9 (by decide))
      (xor_r32_r32_effect_exact 0x207026 0xc9 (by decide))
      h.pc b207026 rfl rfl
    have z : Changed r k root 0x207028 1 ((((reg (stage r k) 1).setWidth 32) ^^^ ((reg (stage r k) 1).setWidth 32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 1,.flags,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i207028 : Site where
  pc := 0x207028
  step := fun s => s.go 0x207030
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x207030
      (nop_m_effect_step 0x207028 [] (by simp [NopPrefix] <;> decide) (by decide) (.sib 0 (some 0) 0 (.d32 0x0)) (by decide) (by decide) (by decide))
      (nop_m_effect_exact 0x207028 [] (by simp [NopPrefix] <;> decide) (by decide) (.sib 0 (some 0) 0 (.d32 0x0)) (by decide) (by decide) (by decide))
      h.pc b207028 rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    exact u.keep z

def i207030 : Site where
  pc := 0x207030
  step := fun s => s.set 0x207034 2 (((memLoad s.ram (s.g 7 + (s.g 1 <<< 0) + 0x0) 8).setWidth 32).setWidth 64)
  guard := fun s _ => Readable s (s.g 7 + (s.g 1 <<< 0) + 0x0) 1
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.sib 7 (some 1) 0 .none).addr (stage r k) 0x207034 = s.g 7 + (s.g 1 <<< 0) + 0x0 := by
      change reg (stage r k) 7 + (reg (stage r k) 1 <<< 0) + 0x0 = _
      exact (by rw [u.regs,u.regs])
    have rd := (u.backed g).busData
    rw [←addr] at rd
    obtain ⟨t,edge,e⟩ := plain h 0x207034
      (movzx_r32_m8_effect_step_data 0x207030 2 (.sib 7 (some 1) 0 .none) (by decide) (by decide) (by decide))
      (movzx_r32_m8_effect_exact_data 0x207030 2 (.sib 7 (some 1) 0 .none) (by decide) (by decide) (by decide))
      ⟨h.pc,rd.limit,rd⟩ b207030 rfl rfl
    have z : Changed r k root 0x207034 2 (((memLoad (stage r k).external ((AddrMode.sib 7 (some 1) 0 .none).addr (stage r k) 0x207034) 8).setWidth 32).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [Backed.load (n := 8) rd,stage_ram,addr,u.load 8 g])

def i207034 : Site where
  pc := 0x207034
  step := fun s => (s.go 0x207037).signal 4 (condHolds 4 (cmpSpec ((s.g 2).setWidth 8) (memLoad s.ram (s.g 6 + (s.g 1 <<< 0) + 0x0) 8)))
  guard := fun s _ => Readable s (s.g 6 + (s.g 1 <<< 0) + 0x0) 1
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.sib 6 (some 1) 0 .none).addr (stage r k) 0x207037 = s.g 6 + (s.g 1 <<< 0) + 0x0 := by
      change reg (stage r k) 6 + (reg (stage r k) 1 <<< 0) + 0x0 = _
      exact (by rw [u.regs,u.regs])
    have rd := (u.backed g).busData
    rw [←addr] at rd
    obtain ⟨t,edge,e⟩ := plain h 0x207037
      (cmp_r8_m8_effect_step_data 0x207034 2 (by decide) (.sib 6 (some 1) 0 .none) (by decide) (by decide) (by decide))
      (cmp_r8_m8_effect_exact_data 0x207034 2 (by decide) (.sib 6 (some 1) 0 .none) (by decide) (by decide) (by decide))
      ⟨h.pc,rd.limit,rd⟩ b207034 rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    have f : flags t = cmpSpec ((reg (stage r k) 2).setWidth 8) (memLoad (stage r k).external ((AddrMode.sib 6 (some 1) 0 .none).addr (stage r k) 0x207037) 8) := exactFlags e.flags
    refine signal (u.keep z) ?_
    rw [cc,(Fetched.result edge o).next o]
    change condHolds 4 (flags t) = _
    rw [f]
    exact (by rw [Backed.load (n := 8) rd,stage_ram,addr,u.load 8 g,u.regs])

def i207037 : Site where
  pc := 0x207037
  step := fun s => s.go (if (!s.bit) then 0x207046 else 0x207039)
  guard := fun s _ => s.test = 4
  sound := by
    intro r k root P s o h map u g
    exact u.keep (cond8 o h 5 0xd (!s.bit) (u.ne g) b207037 (by decide))

def i207039 : Site where
  pc := 0x207039
  step := fun s => (s.go 0x20703b).signal 4 (((((s.g 2).setWidth 8) &&& ((s.g 2).setWidth 8)) == 0))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x20703b
      (test_r8_r8_effect_step 0x207039 0xd2 (by decide) (by decide) (by decide))
      (test_r8_r8_effect_exact 0x207039 0xd2 (by decide) (by decide) (by decide))
      h.pc b207039 rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    have f : (flags t).ZF = ((((reg (stage r k) 2).setWidth 8) &&& ((reg (stage r k) 2).setWidth 8)) == 0) := e.flags.2.2.2.1
    refine signal (u.keep z) ?_
    rw [cc,(Fetched.result edge o).next o]
    change (flags t).ZF = _
    rw [f]
    exact (by rw [u.regs])

def i20703b : Site where
  pc := 0x20703b
  step := fun s => s.go (if s.bit then 0x207048 else 0x20703d)
  guard := fun s _ => s.test = 4
  sound := by
    intro r k root P s o h map u g
    exact u.keep (cond8 o h 4 0xb s.bit (u.cond g (by decide)) b20703b (by decide))

def i20703d : Site where
  pc := 0x20703d
  step := fun s => s.set 0x207040 1 ((s.g 1) + 1)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x207040
      (inc_r64_effect_step 0x20703d 0x48 0xc1 (by decide) (by decide) (by decide))
      (inc_r64_effect_exact 0x20703d 0x48 0xc1 (by decide) (by decide) (by decide))
      h.pc b20703d rfl rfl
    have z : Changed r k root 0x207040 1 ((reg (stage r k) 1) + 1) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 1,.flags,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i207040 : Site where
  pc := 0x207040
  step := fun s => (s.go 0x207044).signal 4 (condHolds 4 (cmpSpec (s.g 1) (0x40#64)))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x207044
      (cmp_r64_imm8_effect_step 0x207040 0x48 0xf9 0x40 (by decide) (by decide) (by decide))
      (cmp_r64_imm8_effect_exact 0x207040 0x48 0xf9 0x40 (by decide) (by decide) (by decide))
      h.pc b207040 rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    have f : flags t = cmpSpec (reg (stage r k) 1) (0x40#64) := exactFlags e.flags
    refine signal (u.keep z) ?_
    rw [cc,(Fetched.result edge o).next o]
    change condHolds 4 (flags t) = _
    rw [f]
    exact (by rw [u.regs])

def i207044 : Site where
  pc := 0x207044
  step := fun s => s.go (if (!s.bit) then 0x207030 else 0x207046)
  guard := fun s _ => s.test = 4
  sound := by
    intro r k root P s o h map u g
    exact u.keep (cond8 o h 5 0xea (!s.bit) (u.ne g) b207044 (by decide))

def i207046 : Site where
  pc := 0x207046
  step := fun s => s.pop 0x207047 5
  guard := fun s _ => Cell s.ram (s.g 4)
  sound := by
    intro r k root P s o h map u g
    exact u.pop (Low.pop o h (u.regs 4) (u.top g) 0x5d (by unfold PopOpcode; decide) (by decide) b207046)

def i207047 : Site where
  pc := 0x207047
  step := fun s => s.set (memLoad s.ram (s.g 4) 64) 4 (s.g 4 + 8)
  guard := fun s _ => Cell s.ram (s.g 4) ∧ (memLoad s.ram (s.g 4) 64).toNat < 2^32
  sound := by
    intro r k root P s o h map u g
    exact u.change (leave o h (u.regs 4) (u.top g.1) g.2 b207047) rfl

def i207048 : Site where
  pc := 0x207048
  step := fun s => s.set 0x20704d 0 (((0x1#32)).setWidth 64)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x20704d
      (mov_r32_imm32_effect_step 0x207048 0xb8 (by unfold MovImmOpcode; decide) 0x1)
      (mov_r32_imm32_effect_exact 0x207048 0xb8 (by unfold MovImmOpcode; decide) 0x1)
      h.pc b207048 rfl rfl
    have z : Changed r k root 0x20704d 0 (((0x1#32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl)
    exact u.change z (rfl)

def i20704d : Site where
  pc := 0x20704d
  step := fun s => s.pop 0x20704e 5
  guard := fun s _ => Cell s.ram (s.g 4)
  sound := by
    intro r k root P s o h map u g
    exact u.pop (Low.pop o h (u.regs 4) (u.top g) 0x5d (by unfold PopOpcode; decide) (by decide) b20704d)

def i20704e : Site where
  pc := 0x20704e
  step := fun s => s.set (memLoad s.ram (s.g 4) 64) 4 (s.g 4 + 8)
  guard := fun s _ => Cell s.ram (s.g 4) ∧ (memLoad s.ram (s.g 4) 64).toNat < 2^32
  sound := by
    intro r k root P s o h map u g
    exact u.change (leave o h (u.regs 4) (u.top g.1) g.2 b20704e) rfl

end Code

open Code

inductive Edit where
  | none
  | mode (ino : Fin 256)
  | offset (file : Fin 128)
  | allocate (ino : Fin 256)

def nodeBase (i : Fin 256) : Nat := 0x222ae0 + i.val * 0x2068

def Edit.contains (e : Edit) (x : Word) : Prop :=
  match e with
  | .none => False
  | .mode i => nodeBase i + 16 ≤ x.toNat ∧ x.toNat < nodeBase i + 20
  | .offset f => (ofileAddr f).toNat + 16 ≤ x.toNat ∧ x.toNat < (ofileAddr f).toNat + 24
  | .allocate i => (nodeBase i ≤ x.toNat ∧ x.toNat < nodeBase i + 0x2068) ∨
      (0x4292e0 ≤ x.toNat ∧ x.toNat < 0x4292e8)

def Scratch (a : Word) (n : Nat) (x : Word) : Prop := RangeMask a n x

def Mask (sp : Word) (scratch : Word → Prop) (e : Edit) (x : Word) : Prop :=
  StackPart sp x ∨ (0x629300 ≤ x.toNat ∧ scratch x) ∨ e.contains x

def pathBuffers (x : Word) := Scratch 0x629300 256 x ∨ Scratch 0x629400 61 x

def InTables (x : Word) : Prop := 0x20d210 ≤ x.toNat ∧ x.toNat < 0x629300

theorem tablesOff {e : Edit} {B : Word → Prop} {x : Word} (h : InTables x)
    (off : ¬ e.contains x) : ¬ Mask sp B e x := by
  rintro (⟨lo,_⟩ | ⟨lo,_⟩ | hit)
  · have := h.2; omega
  · exact Nat.not_lt_of_ge lo h.2
  · exact off hit

theorem editBounds {e : Edit} {x : Word} (hit : e.contains x) :
    (0x211d60 ≤ x.toNat ∧ x.toNat < 0x212960) ∨ (0x222ae0 ≤ x.toNat ∧ x.toNat < 0x4292e8) := by
  cases e with
  | none => exact False.elim hit
  | offset f => have := ofileAddr_bounds f; unfold Edit.contains at hit; left; omega
  | mode i => have := i.isLt; simp only [Edit.contains,nodeBase] at hit; right; omega
  | allocate i => have := i.isLt; simp only [Edit.contains,nodeBase] at hit; right; omega

structure Preserved (r : KernelRun) (k l : Nat) (e : Edit) : Prop where
  noIssue : ∀ t, k ≤ t → t < l → NoIssue r t
  each : ∀ t, k ≤ t → t < l → ∀ x, InTables x → ¬ e.contains x →
    (r.state (t+1)).cpu.external[x]? = (r.state t).cpu.external[x]?
  tables : ∀ x, InTables x → ¬ e.contains x →
    (r.state l).cpu.external[x]? = (r.state k).cpu.external[x]?
  descriptors : ConfinedFds (r.state k).cpu.external → ConfinedFds (r.state l).cpu.external
  waits : ∀ b n, b+n = k → Pipes.Frames r b n → Pipes.Waits r b n (n+(l-k))

theorem preserve {B : Word → Prop} {e : Edit} (fl : Flow r k l (Mask sp B e)) :
    Preserved r k l e := by
  refine ⟨fl.quiet,?_,?_,?_,?_⟩
  · intro t lo hi x h off
    have := h.2
    exact fl.tick t lo hi x (by omega) (tablesOff h off)
  · intro x h off
    have := h.2
    exact fl.frame x (.inl (by omega)) (tablesOff h off)
  · intro cf slot j d wr val
    have eq := fdReadPreserved_of_flow (s := slot) (j := j) fl (by
      intro b hb
      have := fdAddr_bounds slot j
      have addr := Pipes.small_add (a := fdAddr slot j) (i := b) (by omega)
      apply tablesOff ⟨by omega,by omega⟩
      intro hit
      have := editBounds hit
      omega)
    rw [eq.1] at val
    rw [eq.2]
    exact cf slot j d wr val
  · intro b n start fr
    subst k
    have walk (i : Nat) (hi : b+n+i ≤ l) : Pipes.Waits r b n (n+i) := by
      induction i with
      | zero => exact .refl fr
      | succ i ih =>
        have prev := ih (by omega)
        have stat (d : Harness.Pipe) : Pipes.Stationary r (b+(n+i)) d := by
          apply flowStationary fl d _ _ (by omega) (by omega)
          intro x lo hi
          have bd := pipeAddr_bounds (bootPipe d)
          rw [pipeAddr_bootPipe] at bd
          apply tablesOff ⟨by omega,by omega⟩
          intro hit
          have := editBounds hit
          omega
        exact prev.add (.of_all prev.frames stat) (fl.quiet _ (by omega) (by omega))
    exact walk _ (by have := fl.order; omega)

open Transfer
variable {who : Fin 16} {src dst : Word}

variable {entry : Nat}

variable {v : View}

structure Copied (r : KernelRun) (entry l : Nat) (root ret : Word)
    (who : Fin 16) (src dst : Word) (count : Nat) : Prop where
  dest : Reached r l root 0x203f41
  flow : Flow r entry l (StrMask (reg (stage r entry) 4) dst count)
  reply : StringReply (r.state entry).cpu.external (r.state l).cpu.external
    who src dst 256 count (reg (stage r l) 0)
  ptr : reg (stage r l) 4 = reg (stage r entry) 4 - 48 - 56
  buf : reg (stage r l) 12 = dst
  saved : Words (r.state l).cpu.external (reg (stage r entry) 4 - 48) (readStack r entry ret).tail

variable {count : Nat} {ans : Word}

private theorem addZero (w : Word) : w + 0 = w := BitVec.add_zero w

structure Segment (r : KernelRun) (k l : Nat) (root : Word) (P : Word → Prop)
    (v : View) : Prop where
  reach : Reached r l root v.pc
  model : Mirrors r l v
  flow : Flow r k l P
  map : Direct.Mapped r l root

theorem beginSegment (P : Word → Prop) (h : Reached r k root p) (map : Direct.Mapped r k root) :
    Segment r k k root P (Code.initial r k p) := ⟨h,beginView,.refl,map⟩

theorem Segment.next (h : Segment r k l root P v) (o : Ordinary r)
    (i : Site) (pc : v.pc = i.pc) (valid : i.guard v (locked P)) :
    Segment r k (l+1) root P (i.step v) := by
  have d := i.sound o (pc ▸ h.reach) h.map h.model valid
  exact ⟨d.1,d.2.1,h.flow.trans (d.2.2.allow (fun _ a => a.1)),
    d.2.2.mapped h.map (fun _ a b => b.2 a)⟩

theorem Segment.dest (h : Segment r k l root P v) (eq : v.pc = p) : Reached r l root p :=
  eq ▸ h.reach

def LowArea (m : Ram) (a : Word) (n : Nat) := Backed m a n ∧ a.toNat + n ≤ 0x1600000

theorem areaRead {m : Ram} {n : Nat} (h : LowArea m a n) (eq : v.ram = m) :
    Readable v a n := by
  subst m
  refine ⟨h.1,?_⟩
  intro j hj
  have := h.2
  exact .inl (by rw [h.1.addr hj]; omega)

theorem areaWrite {m : Ram} {n : Nat} (h : LowArea m a n) (eq : v.ram = m)
    (mask : ∀ j < n, P (a + BitVec.ofNat 64 j)) : WritableBytes v a n (locked P) := by
  subst m
  refine ⟨h.1,h.2,?_⟩
  intro j hj
  refine ⟨mask j hj,?_⟩
  intro t
  have lo : 0x1a00000 ≤ (a + BitVec.ofNat 64 j).toNat := t.1
  rw [h.1.addr hj] at lo
  have := h.2
  omega

def execTarget (m : Ram) (bp : Word) := memLoad m (bp + 0xffffffffffffffec) 32

def inodeOffset (idx : BitVec 32) :=
  BitVec.ofInt 64 ((idx.setWidth 64).toInt * (0x2068#64).toInt)

def execMode (m : Ram) (idx : BitVec 32) := memLoad m (inodeOffset idx + 0x222af0) 32

def execAllowed (mode owner uid : BitVec 32) : Bool :=
  (((if owner = uid then mode >>> 6 else mode).setWidth 8) &&& 1) != 0

def execVerdict (m : Ram) (bp proc status : Word) : Word :=
  let i := execTarget m bp
  let mode := execMode m i
  if status ≠ 0#64 then status
  else if i = 0xffffffff#32 then enoent
  else if 0xf000#32 &&& mode ≠ 0x8000#32 then eacces
  else if execAllowed mode (memLoad m (inodeOffset i + 0x222af4) 32) (memLoad m (proc + 0x2bc) 32)
    then 0#64 else eacces

structure ExecAreas (m : Ram) (bp proc out status : Word) : Prop where
  target : status = 0 → LowArea m (bp + 0xffffffffffffffec) 4
  mode : status = 0 → execTarget m bp ≠ 0xffffffff#32 →
    LowArea m (inodeOffset (execTarget m bp) + 0x222af0) 4
  owner : status = 0 → execTarget m bp ≠ 0xffffffff#32 →
    LowArea m (inodeOffset (execTarget m bp) + 0x222af4) 4
  uid : LowArea m (proc + 0x2bc) 4
  output : LowArea m out 4
  outside : 0x629300 ≤ out.toNat

private theorem execCond (m owner uid : BitVec 32) :
    ((((if !(condHolds 4 (cmpSpec (((owner.setWidth 64).setWidth 32)) uid))
      then ((m.setWidth 64).setWidth 32)
      else (((((((m.setWidth 64).setWidth 32).setWidth 64).setWidth 32) >>> 6).setWidth 64).setWidth 32)
      ).setWidth 64).setWidth 8 &&& 1) == 0) = !execAllowed m owner uid := by
  simp only [lo_of_setWidth64,condHolds_4,cmpSpec_ZF,execAllowed,bne, Bool.not_not]
  rw [BitVec.setWidth_setWidth (by decide)]
  by_cases eq : owner = uid <;> simp [eq]

theorem exec_decision (o : Ordinary r) (h : Reached r k root 0x205039)
    (map : Direct.Mapped r k root)
    (areas : ExecAreas (r.state k).cpu.external (reg (stage r k) 5) (reg (stage r k) 14)
      (reg (stage r k) 3) (reg (stage r k) 0)) :
    let m := (r.state k).cpu.external
    let out := reg (stage r k) 3
    let bp := reg (stage r k) 5
    let status := reg (stage r k) 0
    let ans := execVerdict m bp (reg (stage r k) 14) status
    ∃ l, Reached r l root 0x20503e ∧ reg (stage r l) 0 = ans ∧
      reg (stage r l) 4 = reg (stage r k) 4 ∧
      (ans = 0 → memLoad (r.state l).cpu.external out 32 = execTarget m bp) ∧
      Flow r k l (fun x => ans = 0 ∧ RangeMask out 4 x) ∧ Preserved r k l .none := by
  let m := (r.state k).cpu.external
  let out := reg (stage r k) 3
  let bp := reg (stage r k) 5
  let proc := reg (stage r k) 14
  let status := reg (stage r k) 0
  let ans := execVerdict m bp proc status
  let mask := fun x => ans = 0 ∧ RangeMask out 4 x
  let idx := execTarget m bp
  let mode := execMode m idx
  let owner := memLoad m (inodeOffset idx + 0x222af4) 32
  let uid := memLoad m (proc + 0x2bc) 32
  have frame {l : Nat} (f : Flow r k l mask) : Preserved r k l .none :=
    preserve (sp := reg (stage r k) 4) (B := RangeMask out 4)
      (f.allow (fun _ v => .inr (.inl ⟨Nat.le_trans areas.outside v.2.1,v.2⟩)))
  have a := beginSegment (fun _ => False) h map
  have b := a.next o i205039 rfl trivial
  have c := b.next o i20503c rfl rfl
  by_cases success : status = 0#64
  case neg =>
    have pc : Reached r (k+2) root 0x20503e := c.dest (by
      change (if (status &&& status) == 0 then 0x205047 else 0x20503e) = _
      simp [success])
    have eq : ans = status := by unfold ans execVerdict; simp [success]
    have fl : Flow r k (k+2) mask := c.flow.allow (by intro _ bad; contradiction)
    exact ⟨_,pc,(c.model.regs 0).trans eq.symm,c.model.regs 4,
      fun e => False.elim (success (eq.symm.trans e)),fl,frame fl⟩
  have d := c.next o i205047 (by
    change (if (status &&& status) == 0 then 0x205047 else 0x20503e) = 0x205047
    rw [success]; rfl) (areaRead (areas.target success) rfl)
  have e := d.next o i20504a rfl trivial
  have f := e.next o i20504f rfl trivial
  have g := f.next o i205052 rfl rfl
  have cmp : condHolds 4 (cmpSpec (idx.setWidth 64) ((0xffffffff#32).setWidth 64)) =
      decide (idx = 0xffffffff#32) := by
    rw [condHolds_4,cmpSpec_ZF,Bool.eq_iff_iff,beq_iff_eq,decide_eq_true_eq]
    constructor
    · intro eq
      have := congrArg (BitVec.setWidth 32) eq
      rwa [lo_of_setWidth64,lo_of_setWidth64] at this
    · intro eq; rw [eq]
  by_cases missing : idx = 0xffffffff#32
  · have j := g.next o i20509c (by
      change (if condHolds 4 (cmpSpec (idx.setWidth 64) ((0xffffffff#32).setWidth 64))
        then 0x20509c else 0x205054) = 0x20509c
      rw [cmp,ite_eq_left (by simp [missing])]) trivial
    have z := j.next o i2050a3 rfl trivial
    have eq : ans = enoent := by simp [ans,execVerdict,success,show execTarget m bp = _ from missing]
    have fl : Flow r k (k+8) mask := z.flow.allow (by intro _ bad; contradiction)
    exact ⟨_,z.reach,(z.model.regs 0).trans eq.symm,z.model.regs 4,
      fun v => False.elim ((by decide : enoent ≠ 0) (eq.symm.trans v)),fl,frame fl⟩
  have j := g.next o i205054 (by
    change (if condHolds 4 (cmpSpec (idx.setWidth 64) ((0xffffffff#32).setWidth 64))
      then 0x20509c else 0x205054) = 0x205054
    rw [cmp,ite_eq_right (by simp [missing])]) trivial
  have j1 := j.next o i20505b rfl trivial
  have j2 := j1.next o i205060 rfl (areaRead (areas.mode success missing) rfl)
  have j3 := j2.next o i205066 rfl trivial
  have j4 := j3.next o i20506d rfl trivial
  have j5 := j4.next o i205073 rfl rfl
  have kind : condHolds 4 (cmpSpec ((((0xf000#32 &&& mode).setWidth 64).setWidth 32)) 0x8000#32) =
      decide (0xf000#32 &&& mode = 0x8000#32) := by
    rw [lo_of_setWidth64,condHolds_4,cmpSpec_ZF,Bool.eq_iff_iff,beq_iff_eq,decide_eq_true_eq]
  have decision : ans = if 0xf000#32 &&& mode ≠ 0x8000#32 then eacces
      else if execAllowed mode owner uid then 0#64 else eacces := by
    unfold ans execVerdict
    simp only [ne_eq,success,not_true_eq_false,ite_false]
    rw [ite_eq_right missing]
  by_cases regular : 0xf000#32 &&& mode = 0x8000#32
  case neg =>
    have pc : Reached r (k+12) root 0x20503e := j5.dest (by
      change (if !(condHolds 4 (cmpSpec (((0xf000#32 &&& mode).setWidth 64).setWidth 32) 0x8000#32))
        then 0x20503e else 0x205075) = 0x20503e
      rw [kind]; simp [regular])
    have eq := decision.trans (ite_eq_left regular)
    have fl : Flow r k (k+12) mask := j5.flow.allow (by intro _ bad; contradiction)
    exact ⟨_,pc,(j5.model.regs 0).trans eq.symm,j5.model.regs 4,
      fun v => False.elim ((by decide : eacces ≠ 0) (eq.symm.trans v)),fl,frame fl⟩
  have t := j5.next o i205075 (by
    change (if !(condHolds 4 (cmpSpec (((0xf000#32 &&& mode).setWidth 64).setWidth 32) 0x8000#32))
      then 0x20503e else 0x205075) = 0x205075
    rw [kind]; simp [regular]) (areaRead (areas.owner success missing) rfl)
  have t1 := t.next o i20507b rfl (areaRead (areas.mode success missing) rfl)
  have t2 := t1.next o i205081 rfl trivial
  have t3 := t2.next o i205083 rfl trivial
  have t4 := t3.next o i205086 rfl (areaRead areas.uid rfl)
  have t5 := t4.next o i20508d rfl rfl
  have t6 := t5.next o i205090 rfl trivial
  have t7 := t6.next o i205094 rfl rfl
  have branch := execCond mode owner uid
  have atEnd {q : Word} (go : (if !execAllowed mode owner uid then (0x20503e : Word)
      else 0x205096) = q) : Reached r (k+20) root q :=
    t7.dest ((congrArg (fun b : Bool => if b then (0x20503e : Word) else 0x205096) branch).trans go)
  have clear := t7.flow.allow (Q := mask) (by intro _ bad; contradiction)
  by_cases ok : execAllowed mode owner uid = true
  case neg =>
    have eq : ans = eacces := by rw [decision]; simp [regular,ok]
    exact ⟨_,atEnd (by simp [ok]),(t7.model.regs 0).trans eq.symm,t7.model.regs 4,
      fun v => False.elim ((by decide : eacces ≠ 0) (eq.symm.trans v)),clear,frame clear⟩
  have eq : ans = 0 := by rw [decision]; simp [regular,ok]
  have write : Reached r (k+20) root 0x205096 := atEnd (by rw [ok]; rfl)
  have v := beginSegment mask write t7.map
  have out' : reg (stage r (k+20)) 3 + 0 = out := by rw [addZero]; exact t7.model.regs 3
  have field : LowArea (r.state (k+20)).cpu.external out 4 := by
    refine ⟨⟨areas.output.1.lo,areas.output.1.hi,?_⟩,areas.output.2⟩
    intro i lt
    have bd : out.toNat + 4 ≤ 0x1600000 := areas.output.2
    exact clear.live _ (.inl (by rw [Pipes.small_add (by omega)]; omega)) (areas.output.1.live i lt)
  have v1 := v.next o i205096 rfl (by
    change WritableBytes _ (reg (stage r (k+20)) 3 + 0) 4 (locked mask)
    rw [out']
    apply areaWrite field rfl
    intro i lt
    refine ⟨eq,?_⟩
    unfold RangeMask
    rw [field.1.addr lt]
    omega)
  have v2 := v1.next o i205098 rfl trivial
  have v3 := v2.next o i20509a rfl trivial
  have fl := clear.trans v3.flow
  refine ⟨_,v3.reach,?_,(v3.model.regs 4).trans (t7.model.regs 4),?_,fl,frame fl⟩
  · apply (v3.model.regs 0).trans
    let x := lo (stage r (k+20)) 0
    change (x ^^^ x).setWidth 64 = ans
    simp [eq]
  · intro _
    have src : reg (stage r (k+20)) 1 = idx.setWidth 64 := t7.model.regs 1
    have post (x : Word) (lt : x.toNat < 0x1600000) :
        (r.state (k+23)).cpu.external[x]? =
          (memStore (r.state (k+20)).cpu.external out idx)[x]? := by
      have z := v3.model.mem x (.inl lt)
      change _ = (memStore (r.state (k+20)).cpu.external (reg (stage r (k+20)) 3 + 0)
        ((reg (stage r (k+20)) 1).setWidth 32))[x]? at z
      rwa [src,lo_of_setWidth64,out'] at z
    exact memLoad_after_store_self post field.2 (by decide) (by decide)

def processSlot (bp : Word) := bp + 0xffffffffffffffb0
def savedProcess (m : Ram) (bp : Word) := memLoad m (processSlot bp) 64

def enotdir : Word := 0xffffffffffffffec

def dirCheck (mode owner uid : BitVec 32) : Word :=
  if mode &&& 0xf000#32 = 0x4000#32 then
    if execAllowed mode owner uid then 0 else eacces
  else enotdir

def classifyLeaf (m : Ram) (leaf : Word) : Word :=
  if memLoad m (leaf + 0) 8 ≠ 0x2e#8 then 0x2040f5
  else if memLoad m (leaf + 1) 8 = 0#8 then 0x204200
  else if memLoad m (leaf + 1) 8 = 0x2e#8 ∧ memLoad m (leaf + 2) 8 = 0#8 then 0x20420c
  else 0x2040f5

def OutputSlots (dir target : Word) (x : Word) :=
  RangeMask dir 4 x ∨ RangeMask target 4 x

end RamfsPath
end JobChannel.HTTPS.Agent.Low
