import Harness.Proofs.RamfsStringSites
import Harness.Proofs.RamfsResolve
import X86Proofs.Instructions.Add.Generated.AccImm32.Triple
import X86Proofs.Instructions.Add.Generated.Imm32.Triple
import X86Proofs.Instructions.Add.Generated.Imm8.Triple
import X86Proofs.Instructions.Add.Generated.R8Imm8.Triple
import X86Proofs.Instructions.Add.Generated.RM.Triple
import X86Proofs.Instructions.Add.Generated.RR.Triple
import X86Proofs.Instructions.And.Generated.AccImm32.Triple
import X86Proofs.Instructions.And.Generated.Imm32.Triple
import X86Proofs.Instructions.And.Generated.RM.Triple
import X86Proofs.Instructions.And.Generated.RR.Triple
import X86Proofs.Instructions.Cmov.Generated.RR.Triple
import X86Proofs.Instructions.Cmp.Generated.Imm32.Triple
import X86Proofs.Instructions.Cmp.Generated.Imm8.Triple
import X86Proofs.Instructions.Cmp.Generated.M8Imm8.Triple
import X86Proofs.Instructions.Cmp.Generated.MImm8.Triple
import X86Proofs.Instructions.Cmp.Generated.MR.Triple
import X86Proofs.Instructions.Cmp.Generated.RM.Triple
import X86Proofs.Instructions.Cmp.Generated.RR.Triple
import X86Proofs.Instructions.Dec.Generated.R.Triple
import X86Proofs.Instructions.Imul.Generated.RRImm32.Triple
import X86Proofs.Instructions.Inc.Generated.R.Triple
import X86Proofs.Instructions.Lea.Generated.RM.Triple
import X86Proofs.Instructions.Lea.Triple
import X86Proofs.Instructions.Mov.Generated.M8R8.Triple
import X86Proofs.Instructions.Mov.Generated.MImm32C7.Triple
import X86Proofs.Instructions.Mov.Generated.MR.Triple
import X86Proofs.Instructions.Mov.Generated.RM.Triple
import X86Proofs.Instructions.Mov.Triple
import X86Proofs.Instructions.MovLoad.Triple
import X86Proofs.Instructions.MovStore.Triple
import X86Proofs.Instructions.Movzx.Generated.RM16.Triple
import X86Proofs.Instructions.Movzx.Generated.RM8.Triple
import X86Proofs.Instructions.Mul.Generated.R.Triple
import X86Proofs.Instructions.NopMem.Triple
import X86Proofs.Instructions.Not.Generated.R.Triple
import X86Proofs.Instructions.Or.Generated.Imm32.Triple
import X86Proofs.Instructions.Or.Generated.RR.Triple
import X86Proofs.Instructions.Sar.Generated.R.Triple
import X86Proofs.Instructions.Setcc.Generated.R8.Triple
import X86Proofs.Instructions.Shl.Generated.R.Triple
import X86Proofs.Instructions.Shl.Generated.R8.Triple
import X86Proofs.Instructions.Shr.Generated.R.Triple
import X86Proofs.Instructions.Sub.Generated.Imm8.Triple
import X86Proofs.Instructions.Sub.Generated.RM.Triple
import X86Proofs.Instructions.Sub.Generated.RR.Triple
import X86Proofs.Instructions.Test.Generated.AccImm8.Triple
import X86Proofs.Instructions.Test.Generated.R8.Triple
import X86Proofs.Instructions.Test.Generated.R8Imm8.Triple
import X86Proofs.Instructions.Test.Generated.RR.Triple
import X86Proofs.Instructions.Xor.Generated.RR.Triple

noncomputable section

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

def i204250 : Site where
  pc := 0x204250
  step := fun s => (s.go 0x204257).signal 4 (condHolds 4 (cmpSpec (memLoad s.ram (s.g 7 + 0x2c4) 32) (0x0#32)))
  guard := fun s _ => Readable s (s.g 7 + 0x2c4) 4
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 7 (.d32 0x2c4)).addr (stage r k) 0x204257 = s.g 7 + 0x2c4 := by
      change reg (stage r k) 7 + 0x2c4 = _
      exact (by rw [u.regs])
    have rd := (u.backed g).busData
    rw [←addr] at rd
    obtain ⟨t,edge,e⟩ := plain h 0x204257
      (cmp_m32_imm8_effect_step_data 0x204250 (.base 7 (.d32 0x2c4)) (by decide) (by decide) (by decide) 0x0)
      (cmp_m32_imm8_effect_exact_data 0x204250 (.base 7 (.d32 0x2c4)) (by decide) (by decide) (by decide) 0x0)
      ⟨h.pc,rd.limit,rd⟩ b204250 rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    have f : flags t = cmpSpec (memLoad (stage r k).external ((AddrMode.base 7 (.d32 0x2c4)).addr (stage r k) 0x204257) 32) (0x0#32) := exactFlags e.flags
    refine signal (u.keep z) ?_
    rw [cc,(Fetched.result edge o).next o]
    change condHolds 4 (flags t) = _
    rw [f]
    exact (by rw [Backed.load (n := 32) rd,stage_ram,addr,u.load 32 g])

def i204257 : Site where
  pc := 0x204257
  step := fun s => s.go (if s.bit then 0x2042d2 else 0x204259)
  guard := fun s _ => s.test = 4
  sound := by
    intro r k root P s o h map u g
    exact u.keep (cond8 o h 4 0x79 s.bit (u.cond g (by decide)) b204257 (by decide))

def i204259 : Site where
  pc := 0x204259
  step := fun s => s.push 0x20425a (s.g 5)
  guard := fun s P => StackSlot s P
  sound := by
    intro r k root P s o h map u g
    exact u.push g (Low.push o h (by rw [u.regs]) (u.cell g.cell) 0x55 (by unfold PushOpcode; decide) b204259) (u.regs _)

def i20425a : Site where
  pc := 0x20425a
  step := fun s => s.set 0x20425d 5 ((s.g 4))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x20425d
      (mov_r64_r64_effect_step 0x20425a 0x48 0xe5 (by decide) (by decide))
      (mov_r64_r64_effect_exact 0x20425a 0x48 0xe5 (by decide) (by decide))
      h.pc b20425a rfl rfl
    have z : Changed r k root 0x20425d 5 ((reg (stage r k) 4)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 5,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i20425d : Site where
  pc := 0x20425d
  step := fun s => s.push 0x20425f (s.g 14)
  guard := fun s P => StackSlot s P
  sound := by
    intro r k root P s o h map u g
    exact u.push g (Low.pushHi o h (by rw [u.regs]) (u.cell g.cell) 0x56 (by unfold PushOpcode; decide) b20425d) (u.regs _)

def i20425f : Site where
  pc := 0x20425f
  step := fun s => s.push 0x204260 (s.g 3)
  guard := fun s P => StackSlot s P
  sound := by
    intro r k root P s o h map u g
    exact u.push g (Low.push o h (by rw [u.regs]) (u.cell g.cell) 0x53 (by unfold PushOpcode; decide) b20425f) (u.regs _)

def i204260 : Site where
  pc := 0x204260
  step := fun s => s.set 0x204264 4 ((s.g 4) - (0x30#64))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204264
      (sub_r64_imm8_effect_step 0x204260 0x48 0xec 0x30 (by decide) (by decide) (by decide))
      (sub_r64_imm8_effect_exact 0x204260 0x48 0xec 0x30 (by decide) (by decide) (by decide))
      h.pc b204260 rfl rfl
    have z : Changed r k root 0x204264 4 ((reg (stage r k) 4) - (0x30#64)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 4,.flags,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i204264 : Site where
  pc := 0x204264
  step := fun s => s.set 0x204267 3 ((s.g 2))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204267
      (mov_r64_r64_effect_step 0x204264 0x48 0xd3 (by decide) (by decide))
      (mov_r64_r64_effect_exact 0x204264 0x48 0xd3 (by decide) (by decide))
      h.pc b204264 rfl rfl
    have z : Changed r k root 0x204267 3 ((reg (stage r k) 2)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 3,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i204267 : Site where
  pc := 0x204267
  step := fun s => s.set 0x20426b 1 ((s.g 5 + 0xffffffffffffffe8))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x20426b
      (lea_r64_effect_step 0x204267 0x48 (by decide) 1 (.base 5 (.d8 0xe8)) (by decide) (by decide) (by decide))
      (lea_r64_effect_exact 0x204267 0x48 (by decide) 1 (.base 5 (.d8 0xe8)) (by decide) (by decide) (by decide))
      h.pc b204267 rfl rfl
    have z : Changed r k root 0x20426b 1 ((reg (stage r k) 5 + 0xffffffffffffffe8)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i20426b : Site where
  pc := 0x20426b
  step := fun s => s.set 0x20426f 8 ((s.g 5 + 0xffffffffffffffec))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x20426f
      (lea_r64_effect_step 0x20426b 0x4c (by decide) 0 (.base 5 (.d8 0xec)) (by decide) (by decide) (by decide))
      (lea_r64_effect_exact 0x20426b 0x4c (by decide) 0 (.base 5 (.d8 0xec)) (by decide) (by decide) (by decide))
      h.pc b20426b rfl rfl
    have z : Changed r k root 0x20426f 8 ((reg (stage r k) 5 + 0xffffffffffffffec)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 8,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i20426f : Site where
  pc := 0x20426f
  step := fun s => s.set 0x204274 2 (((0x629300#32)).setWidth 64)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204274
      (mov_r32_imm32_effect_step 0x20426f 0xba (by unfold MovImmOpcode; decide) 0x629300)
      (mov_r32_imm32_effect_exact 0x20426f 0xba (by unfold MovImmOpcode; decide) 0x629300)
      h.pc b20426f rfl rfl
    have z : Changed r k root 0x204274 2 (((0x629300#32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl)
    exact u.change z (rfl)

def i204274 : Site where
  pc := 0x204274
  step := fun s => s.set 0x20427a 9 (((0x629400#32)).setWidth 64)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x20427a
      (mov_r32_imm32_rex_effect_step 0x204274 0x41 0xb9 (by decide) (by unfold MovImmOpcode; decide) 0x629400)
      (mov_r32_imm32_rex_effect_exact 0x204274 0x41 0xb9 (by decide) (by unfold MovImmOpcode; decide) 0x629400)
      h.pc b204274 rfl rfl
    have z : Changed r k root 0x20427a 9 (((0x629400#32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 9,.rip]; simp; exact ne) rfl)
    exact u.change z (rfl)

def i20427a : Site where
  pc := 0x20427a
  step := fun s => s.set 0x20427d 14 ((s.g 7))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x20427d
      (mov_r64_r64_effect_step 0x20427a 0x49 0xfe (by decide) (by decide))
      (mov_r64_r64_effect_exact 0x20427a 0x49 0xfe (by decide) (by decide))
      h.pc b20427a rfl rfl
    have z : Changed r k root 0x20427d 14 ((reg (stage r k) 7)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 14,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i20427d : Site where
  pc := 0x20427d
  step := fun s => s.push 0x203f10 0x204282
  guard := fun s P => StackSlot s P
  sound := by
    intro r k root P s o h map u g
    exact u.push g (call o h (by rw [u.regs]) (u.cell g.cell) 0xfffffc8e b20427d (by decide)) rfl

def i204282 : Site where
  pc := 0x204282
  step := fun s => (s.go 0x204285).signal 4 ((((s.g 0) &&& (s.g 0)) == 0))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204285
      (test_r64_r64_effect_step 0x204282 0x48 0xc0 (by decide) (by decide))
      (test_r64_r64_effect_exact 0x204282 0x48 0xc0 (by decide) (by decide))
      h.pc b204282 rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    have f : (flags t).ZF = (((reg (stage r k) 0) &&& (reg (stage r k) 0)) == 0) := e.flags.2.2.2.1
    refine signal (u.keep z) ?_
    rw [cc,(Fetched.result edge o).next o]
    change (flags t).ZF = _
    rw [f]
    exact (by rw [u.regs])

def i204285 : Site where
  pc := 0x204285
  step := fun s => s.go (if (!s.bit) then 0x204302 else 0x204287)
  guard := fun s _ => s.test = 4
  sound := by
    intro r k root P s o h map u g
    exact u.keep (cond8 o h 5 0x7b (!s.bit) (u.ne g) b204285 (by decide))

def i204287 : Site where
  pc := 0x204287
  step := fun s => s.set 0x20428a 0 (((memLoad s.ram (s.g 5 + 0xffffffffffffffec) 32)).setWidth 64)
  guard := fun s _ => Readable s (s.g 5 + 0xffffffffffffffec) 4
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 5 (.d8 0xec)).addr (stage r k) 0x20428a = s.g 5 + 0xffffffffffffffec := by
      change reg (stage r k) 5 + 0xffffffffffffffec = _
      exact (by rw [u.regs])
    have rd := (u.backed g).busData
    rw [←addr] at rd
    obtain ⟨t,edge,e⟩ := plain h 0x20428a
      (mov_r32_m32_low_effect_step_data 0x204287 0 (.base 5 (.d8 0xec)) (by decide) (by decide) (by decide))
      (mov_r32_m32_low_effect_exact_data 0x204287 0 (.base 5 (.d8 0xec)) (by decide) (by decide) (by decide))
      ⟨h.pc,rd.limit,rd⟩ b204287 rfl rfl
    have z : Changed r k root 0x20428a 0 (((memLoad (stage r k).external ((AddrMode.base 5 (.d8 0xec)).addr (stage r k) 0x20428a) 32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [Backed.load (n := 32) rd,stage_ram,addr,u.load 32 g])

def i20428a : Site where
  pc := 0x20428a
  step := fun s => s.set 0x20428f 1 (((0xffffffff#32)).setWidth 64)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x20428f
      (mov_r32_imm32_effect_step 0x20428a 0xb9 (by unfold MovImmOpcode; decide) 0xffffffff)
      (mov_r32_imm32_effect_exact 0x20428a 0xb9 (by unfold MovImmOpcode; decide) 0xffffffff)
      h.pc b20428a rfl rfl
    have z : Changed r k root 0x20428f 1 (((0xffffffff#32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl)
    exact u.change z (rfl)

def i20428f : Site where
  pc := 0x20428f
  step := fun s => (s.go 0x204292).signal 4 (condHolds 4 (cmpSpec (s.g 0) (s.g 1)))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204292
      (cmp_r64_r64_effect_step 0x20428f 0x48 0xc8 (by decide) (by decide))
      (cmp_r64_r64_effect_exact 0x20428f 0x48 0xc8 (by decide) (by decide))
      h.pc b20428f rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    have f : flags t = cmpSpec (reg (stage r k) 0) (reg (stage r k) 1) := exactFlags e.flags
    refine signal (u.keep z) ?_
    rw [cc,(Fetched.result edge o).next o]
    change condHolds 4 (flags t) = _
    rw [f]
    exact (by rw [u.regs,u.regs])

def i204292 : Site where
  pc := 0x204292
  step := fun s => s.go (if s.bit then 0x2042da else 0x204294)
  guard := fun s _ => s.test = 4
  sound := by
    intro r k root P s o h map u g
    exact u.keep (cond8 o h 4 0x46 s.bit (u.cond g (by decide)) b204292 (by decide))

def i204294 : Site where
  pc := 0x204294
  step := fun s => s.set 0x20429b 0 (BitVec.ofInt 64 ((s.g 0).toInt * (0x2068#64).toInt))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x20429b
      (imul_r64_r64_imm32_effect_step 0x204294 0x48 (by decide) 0xc0 (by decide) 0x2068)
      (imul_r64_r64_imm32_effect_exact 0x204294 0x48 (by decide) 0xc0 (by decide) 0x2068)
      h.pc b204294 rfl rfl
    have z : Changed r k root 0x20429b 0 (BitVec.ofInt 64 ((reg (stage r k) 0).toInt * (0x2068#64).toInt)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i20429b : Site where
  pc := 0x20429b
  step := fun s => s.write 0x2042a3 (s.g 5 + 0xffffffffffffffc8) (0x1#64)
  guard := fun s P => WritableBytes s (s.g 5 + 0xffffffffffffffc8) 8 P
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 5 (.d8 0xc8)).addr (stage r k) 0x2042a3 = s.g 5 + 0xffffffffffffffc8 := by
      change reg (stage r k) 5 + 0xffffffffffffffc8 = _
      exact (by rw [u.regs])
    have wr := u.writeOk g
    rw [←stage_ram,←addr] at wr
    obtain ⟨t,st⟩ := store h 0x2042a3 (0x1#64) wr
      (mov_m64_imm32_effect_step_data 0x20429b 0x48 (by decide) (.base 5 (.d8 0xc8)) (by decide) (by decide) (by decide) 0x1)
      (mov_m64_imm32_effect_exact_data 0x20429b 0x48 (by decide) (.base 5 (.d8 0xc8)) (by decide) (by decide) (by decide) 0x1)
      ⟨h.pc,wr.valid root⟩ b20429b (by exact Lift.applyWrites_mem_external _ _ _) rfl
      (by intro j; simp [movM64Imm32Effect])
    rw [addr] at st
    exact u.store g o h.covered st (rfl)

def i2042a3 : Site where
  pc := 0x2042a3
  step := fun s => s.set 0x2042aa 1 ((memLoad s.ram (s.g 0 + 0x222ae0) 64))
  guard := fun s _ => Readable s (s.g 0 + 0x222ae0) 8
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 0 (.d32 0x222ae0)).addr (stage r k) 0x2042aa = s.g 0 + 0x222ae0 := by
      change reg (stage r k) 0 + 0x222ae0 = _
      exact (by rw [u.regs])
    have rd := (u.backed g).busData
    rw [←addr] at rd
    obtain ⟨t,edge,e⟩ := plain h 0x2042aa
      (mov_r64_m64_effect_step_data 0x2042a3 0x48 (by decide) 1 (.base 0 (.d32 0x222ae0)) (by decide) (by decide) (by decide))
      (mov_r64_m64_effect_exact_data 0x2042a3 0x48 (by decide) 1 (.base 0 (.d32 0x222ae0)) (by decide) (by decide) (by decide))
      ⟨h.pc,rd.limit,rd⟩ b2042a3 rfl rfl
    have z : Changed r k root 0x2042aa 1 ((memLoad (stage r k).external ((AddrMode.base 0 (.d32 0x222ae0)).addr (stage r k) 0x2042aa) 64)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [Backed.load (n := 64) rd,stage_ram,addr,u.load 64 g])

def i2042aa : Site where
  pc := 0x2042aa
  step := fun s => s.write 0x2042ae (s.g 5 + 0xffffffffffffffd0) (s.g 1)
  guard := fun s P => WritableBytes s (s.g 5 + 0xffffffffffffffd0) 8 P
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 5 (.d8 0xd0)).addr (stage r k) 0x2042ae = s.g 5 + 0xffffffffffffffd0 := by
      change reg (stage r k) 5 + 0xffffffffffffffd0 = _
      exact (by rw [u.regs])
    have wr := u.writeOk g
    rw [←stage_ram,←addr] at wr
    obtain ⟨t,st⟩ := store h 0x2042ae (reg (stage r k) 1) wr
      (mov_m64_r64_effect_step_data 0x2042aa 0x48 (by decide) 1 (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide))
      (mov_m64_r64_effect_exact_data 0x2042aa 0x48 (by decide) 1 (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide))
      ⟨h.pc,wr.valid root⟩ b2042aa (by exact Lift.applyWrites_mem_external _ _ _) rfl
      (by intro j; simp [movM64R64Effect])
    rw [addr] at st
    exact u.store g o h.covered st (by rw [u.regs])

def i2042ae : Site where
  pc := 0x2042ae
  step := fun s => s.set 0x2042b4 1 (((memLoad s.ram (s.g 0 + 0x222af0) 32)).setWidth 64)
  guard := fun s _ => Readable s (s.g 0 + 0x222af0) 4
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 0 (.d32 0x222af0)).addr (stage r k) 0x2042b4 = s.g 0 + 0x222af0 := by
      change reg (stage r k) 0 + 0x222af0 = _
      exact (by rw [u.regs])
    have rd := (u.backed g).busData
    rw [←addr] at rd
    obtain ⟨t,edge,e⟩ := plain h 0x2042b4
      (mov_r32_m32_low_effect_step_data 0x2042ae 1 (.base 0 (.d32 0x222af0)) (by decide) (by decide) (by decide))
      (mov_r32_m32_low_effect_exact_data 0x2042ae 1 (.base 0 (.d32 0x222af0)) (by decide) (by decide) (by decide))
      ⟨h.pc,rd.limit,rd⟩ b2042ae rfl rfl
    have z : Changed r k root 0x2042b4 1 (((memLoad (stage r k).external ((AddrMode.base 0 (.d32 0x222af0)).addr (stage r k) 0x2042b4) 32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [Backed.load (n := 32) rd,stage_ram,addr,u.load 32 g])

def i2042b4 : Site where
  pc := 0x2042b4
  step := fun s => s.write 0x2042b7 (s.g 5 + 0xffffffffffffffd8) ((s.g 1).setWidth 32)
  guard := fun s P => WritableBytes s (s.g 5 + 0xffffffffffffffd8) 4 P
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 5 (.d8 0xd8)).addr (stage r k) 0x2042b7 = s.g 5 + 0xffffffffffffffd8 := by
      change reg (stage r k) 5 + 0xffffffffffffffd8 = _
      exact (by rw [u.regs])
    have wr := u.writeOk g
    rw [←stage_ram,←addr] at wr
    obtain ⟨t,st⟩ := store h 0x2042b7 ((reg (stage r k) 1).setWidth 32) wr
      (mov_m32_r32_low_effect_step_data 0x2042b4 1 (.base 5 (.d8 0xd8)) (by decide) (by decide) (by decide))
      (mov_m32_r32_low_effect_exact_data 0x2042b4 1 (.base 5 (.d8 0xd8)) (by decide) (by decide) (by decide))
      ⟨h.pc,wr.valid root⟩ b2042b4 (by exact Lift.applyWrites_mem_external _ _ _) rfl
      (by intro j; simp [movM32R32LowEffect])
    rw [addr] at st
    exact u.store g o h.covered st (by rw [u.regs])

def i2042b7 : Site where
  pc := 0x2042b7
  step := fun s => s.set 0x2042bd 2 (((memLoad s.ram (s.g 0 + 0x222af4) 32)).setWidth 64)
  guard := fun s _ => Readable s (s.g 0 + 0x222af4) 4
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 0 (.d32 0x222af4)).addr (stage r k) 0x2042bd = s.g 0 + 0x222af4 := by
      change reg (stage r k) 0 + 0x222af4 = _
      exact (by rw [u.regs])
    have rd := (u.backed g).busData
    rw [←addr] at rd
    obtain ⟨t,edge,e⟩ := plain h 0x2042bd
      (mov_r32_m32_low_effect_step_data 0x2042b7 2 (.base 0 (.d32 0x222af4)) (by decide) (by decide) (by decide))
      (mov_r32_m32_low_effect_exact_data 0x2042b7 2 (.base 0 (.d32 0x222af4)) (by decide) (by decide) (by decide))
      ⟨h.pc,rd.limit,rd⟩ b2042b7 rfl rfl
    have z : Changed r k root 0x2042bd 2 (((memLoad (stage r k).external ((AddrMode.base 0 (.d32 0x222af4)).addr (stage r k) 0x2042bd) 32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [Backed.load (n := 32) rd,stage_ram,addr,u.load 32 g])

def i2042bd : Site where
  pc := 0x2042bd
  step := fun s => s.write 0x2042c0 (s.g 5 + 0xffffffffffffffdc) ((s.g 2).setWidth 32)
  guard := fun s P => WritableBytes s (s.g 5 + 0xffffffffffffffdc) 4 P
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 5 (.d8 0xdc)).addr (stage r k) 0x2042c0 = s.g 5 + 0xffffffffffffffdc := by
      change reg (stage r k) 5 + 0xffffffffffffffdc = _
      exact (by rw [u.regs])
    have wr := u.writeOk g
    rw [←stage_ram,←addr] at wr
    obtain ⟨t,st⟩ := store h 0x2042c0 ((reg (stage r k) 2).setWidth 32) wr
      (mov_m32_r32_low_effect_step_data 0x2042bd 2 (.base 5 (.d8 0xdc)) (by decide) (by decide) (by decide))
      (mov_m32_r32_low_effect_exact_data 0x2042bd 2 (.base 5 (.d8 0xdc)) (by decide) (by decide) (by decide))
      ⟨h.pc,wr.valid root⟩ b2042bd (by exact Lift.applyWrites_mem_external _ _ _) rfl
      (by intro j; simp [movM32R32LowEffect])
    rw [addr] at st
    exact u.store g o h.covered st (by rw [u.regs])

def i2042c0 : Site where
  pc := 0x2042c0
  step := fun s => s.set 0x2042c6 1 ((((s.g 1).setWidth 32) &&& (0xf000#32)).setWidth 64)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x2042c6
      (and_r32_imm32_effect_step 0x2042c0 0xe1 0xf000 (by decide) (by decide))
      (and_r32_imm32_effect_exact 0x2042c0 0xe1 0xf000 (by decide) (by decide))
      h.pc b2042c0 rfl rfl
    have z : Changed r k root 0x2042c6 1 ((((reg (stage r k) 1).setWidth 32) &&& (0xf000#32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 1,.flags,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i2042c6 : Site where
  pc := 0x2042c6
  step := fun s => (s.go 0x2042cc).signal 4 (condHolds 4 (cmpSpec ((s.g 1).setWidth 32) (0x4000#32)))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x2042cc
      (cmp_r32_imm32_effect_step 0x2042c6 0xf9 0x4000 (by decide) (by decide))
      (cmp_r32_imm32_effect_exact 0x2042c6 0xf9 0x4000 (by decide) (by decide))
      h.pc b2042c6 rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    have f : flags t = cmpSpec ((reg (stage r k) 1).setWidth 32) (0x4000#32) := exactFlags e.flags
    refine signal (u.keep z) ?_
    rw [cc,(Fetched.result edge o).next o]
    change condHolds 4 (flags t) = _
    rw [f]
    exact (by rw [u.regs])

def i2042cc : Site where
  pc := 0x2042cc
  step := fun s => s.go (if (!s.bit) then 0x2042e3 else 0x2042ce)
  guard := fun s _ => s.test = 4
  sound := by
    intro r k root P s o h map u g
    exact u.keep (cond8 o h 5 0x15 (!s.bit) (u.ne g) b2042cc (by decide))

def i2042ce : Site where
  pc := 0x2042ce
  step := fun s => s.set 0x2042d0 0 ((((s.g 0).setWidth 32) ^^^ ((s.g 0).setWidth 32)).setWidth 64)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x2042d0
      (xor_r32_r32_effect_step 0x2042ce 0xc0 (by decide))
      (xor_r32_r32_effect_exact 0x2042ce 0xc0 (by decide))
      h.pc b2042ce rfl rfl
    have z : Changed r k root 0x2042d0 0 ((((reg (stage r k) 0).setWidth 32) ^^^ ((reg (stage r k) 0).setWidth 32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i2042d0 : Site where
  pc := 0x2042d0
  step := fun s => s.go 0x2042ea
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    exact u.keep (jump8 o h 0x18 b2042d0 (by decide))

def i2042da : Site where
  pc := 0x2042da
  step := fun s => s.set 0x2042e1 0 ((0xfffffffffffffffe#64))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x2042e1
      (mov_r64_imm32_effect_step 0x2042da 0x48 0xc0 (by decide) (by decide) (by decide) 0xfffffffe)
      (mov_r64_imm32_effect_exact 0x2042da 0x48 0xc0 (by decide) (by decide) (by decide) 0xfffffffe)
      h.pc b2042da rfl rfl
    have z : Changed r k root 0x2042e1 0 ((0xfffffffffffffffe#64)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl)
    exact u.change z (rfl)

def i2042e1 : Site where
  pc := 0x2042e1
  step := fun s => s.go 0x204302
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    exact u.keep (jump8 o h 0x1f b2042e1 (by decide))

def i2042e3 : Site where
  pc := 0x2042e3
  step := fun s => s.set 0x2042ea 0 ((memLoad s.ram (s.g 0 + 0x222ae8) 64))
  guard := fun s _ => Readable s (s.g 0 + 0x222ae8) 8
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 0 (.d32 0x222ae8)).addr (stage r k) 0x2042ea = s.g 0 + 0x222ae8 := by
      change reg (stage r k) 0 + 0x222ae8 = _
      exact (by rw [u.regs])
    have rd := (u.backed g).busData
    rw [←addr] at rd
    obtain ⟨t,edge,e⟩ := plain h 0x2042ea
      (mov_r64_m64_effect_step_data 0x2042e3 0x48 (by decide) 0 (.base 0 (.d32 0x222ae8)) (by decide) (by decide) (by decide))
      (mov_r64_m64_effect_exact_data 0x2042e3 0x48 (by decide) 0 (.base 0 (.d32 0x222ae8)) (by decide) (by decide) (by decide))
      ⟨h.pc,rd.limit,rd⟩ b2042e3 rfl rfl
    have z : Changed r k root 0x2042ea 0 ((memLoad (stage r k).external ((AddrMode.base 0 (.d32 0x222ae8)).addr (stage r k) 0x2042ea) 64)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [Backed.load (n := 64) rd,stage_ram,addr,u.load 64 g])

def i2042ea : Site where
  pc := 0x2042ea
  step := fun s => s.set 0x2042ed 7 ((s.g 14))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x2042ed
      (mov_r64_r64_effect_step 0x2042ea 0x4c 0xf7 (by decide) (by decide))
      (mov_r64_r64_effect_exact 0x2042ea 0x4c 0xf7 (by decide) (by decide))
      h.pc b2042ea rfl rfl
    have z : Changed r k root 0x2042ed 7 ((reg (stage r k) 14)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i2042ed : Site where
  pc := 0x2042ed
  step := fun s => s.write 0x2042f1 (s.g 5 + 0xffffffffffffffe0) (s.g 0)
  guard := fun s P => WritableBytes s (s.g 5 + 0xffffffffffffffe0) 8 P
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 5 (.d8 0xe0)).addr (stage r k) 0x2042f1 = s.g 5 + 0xffffffffffffffe0 := by
      change reg (stage r k) 5 + 0xffffffffffffffe0 = _
      exact (by rw [u.regs])
    have wr := u.writeOk g
    rw [←stage_ram,←addr] at wr
    obtain ⟨t,st⟩ := store h 0x2042f1 (reg (stage r k) 0) wr
      (mov_m64_r64_effect_step_data 0x2042ed 0x48 (by decide) 0 (.base 5 (.d8 0xe0)) (by decide) (by decide) (by decide))
      (mov_m64_r64_effect_exact_data 0x2042ed 0x48 (by decide) 0 (.base 5 (.d8 0xe0)) (by decide) (by decide) (by decide))
      ⟨h.pc,wr.valid root⟩ b2042ed (by exact Lift.applyWrites_mem_external _ _ _) rfl
      (by intro j; simp [movM64R64Effect])
    rw [addr] at st
    exact u.store g o h.covered st (by rw [u.regs])

def i2042f1 : Site where
  pc := 0x2042f1
  step := fun s => s.set 0x2042f5 2 ((s.g 5 + 0xffffffffffffffc8))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x2042f5
      (lea_r64_effect_step 0x2042f1 0x48 (by decide) 2 (.base 5 (.d8 0xc8)) (by decide) (by decide) (by decide))
      (lea_r64_effect_exact 0x2042f1 0x48 (by decide) 2 (.base 5 (.d8 0xc8)) (by decide) (by decide) (by decide))
      h.pc b2042f1 rfl rfl
    have z : Changed r k root 0x2042f5 2 ((reg (stage r k) 5 + 0xffffffffffffffc8)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i2042f5 : Site where
  pc := 0x2042f5
  step := fun s => s.set 0x2042fa 1 (((0x20#32)).setWidth 64)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x2042fa
      (mov_r32_imm32_effect_step 0x2042f5 0xb9 (by unfold MovImmOpcode; decide) 0x20)
      (mov_r32_imm32_effect_exact 0x2042f5 0xb9 (by unfold MovImmOpcode; decide) 0x20)
      h.pc b2042f5 rfl rfl
    have z : Changed r k root 0x2042fa 1 (((0x20#32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl)
    exact u.change z (rfl)

def i2042fa : Site where
  pc := 0x2042fa
  step := fun s => s.set 0x2042fd 6 ((s.g 3))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x2042fd
      (mov_r64_r64_effect_step 0x2042fa 0x48 0xde (by decide) (by decide))
      (mov_r64_r64_effect_exact 0x2042fa 0x48 0xde (by decide) (by decide))
      h.pc b2042fa rfl rfl
    have z : Changed r k root 0x2042fd 6 ((reg (stage r k) 3)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i204302 : Site where
  pc := 0x204302
  step := fun s => s.set 0x204306 4 ((s.g 4) + (0x30#64))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204306
      (add_r64_imm8_effect_step 0x204302 0x48 0xc4 0x30 (by decide) (by decide) (by decide))
      (add_r64_imm8_effect_exact 0x204302 0x48 0xc4 0x30 (by decide) (by decide) (by decide))
      h.pc b204302 rfl rfl
    have z : Changed r k root 0x204306 4 ((reg (stage r k) 4) + (0x30#64)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 4,.flags,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i204306 : Site where
  pc := 0x204306
  step := fun s => s.pop 0x204307 3
  guard := fun s _ => Cell s.ram (s.g 4)
  sound := by
    intro r k root P s o h map u g
    exact u.pop (Low.pop o h (u.regs 4) (u.top g) 0x5b (by unfold PopOpcode; decide) (by decide) b204306)

def i204307 : Site where
  pc := 0x204307
  step := fun s => s.pop 0x204309 14
  guard := fun s _ => Cell s.ram (s.g 4)
  sound := by
    intro r k root P s o h map u g
    exact u.pop (Low.popHi o h (u.regs 4) (u.top g) 0x5e (by unfold PopOpcode; decide) (by decide) b204307)

def i204309 : Site where
  pc := 0x204309
  step := fun s => s.pop 0x20430a 5
  guard := fun s _ => Cell s.ram (s.g 4)
  sound := by
    intro r k root P s o h map u g
    exact u.pop (Low.pop o h (u.regs 4) (u.top g) 0x5d (by unfold PopOpcode; decide) (by decide) b204309)

def i20430a : Site where
  pc := 0x20430a
  step := fun s => s.set (memLoad s.ram (s.g 4) 64) 4 (s.g 4 + 8)
  guard := fun s _ => Cell s.ram (s.g 4) ∧ (memLoad s.ram (s.g 4) 64).toNat < 2^32
  sound := by
    intro r k root P s o h map u g
    exact u.change (leave o h (u.regs 4) (u.top g.1) g.2 b20430a) rfl

def i204310 : Site where
  pc := 0x204310
  step := fun s => (s.go 0x204317).signal 4 (condHolds 4 (cmpSpec (memLoad s.ram (s.g 7 + 0x2c4) 32) (0x0#32)))
  guard := fun s _ => Readable s (s.g 7 + 0x2c4) 4
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 7 (.d32 0x2c4)).addr (stage r k) 0x204317 = s.g 7 + 0x2c4 := by
      change reg (stage r k) 7 + 0x2c4 = _
      exact (by rw [u.regs])
    have rd := (u.backed g).busData
    rw [←addr] at rd
    obtain ⟨t,edge,e⟩ := plain h 0x204317
      (cmp_m32_imm8_effect_step_data 0x204310 (.base 7 (.d32 0x2c4)) (by decide) (by decide) (by decide) 0x0)
      (cmp_m32_imm8_effect_exact_data 0x204310 (.base 7 (.d32 0x2c4)) (by decide) (by decide) (by decide) 0x0)
      ⟨h.pc,rd.limit,rd⟩ b204310 rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    have f : flags t = cmpSpec (memLoad (stage r k).external ((AddrMode.base 7 (.d32 0x2c4)).addr (stage r k) 0x204317) 32) (0x0#32) := exactFlags e.flags
    refine signal (u.keep z) ?_
    rw [cc,(Fetched.result edge o).next o]
    change condHolds 4 (flags t) = _
    rw [f]
    exact (by rw [Backed.load (n := 32) rd,stage_ram,addr,u.load 32 g])

def i204317 : Site where
  pc := 0x204317
  step := fun s => s.go (if s.bit then 0x204350 else 0x204319)
  guard := fun s _ => s.test = 4
  sound := by
    intro r k root P s o h map u g
    exact u.keep (cond8 o h 4 0x37 s.bit (u.cond g (by decide)) b204317 (by decide))

def i204319 : Site where
  pc := 0x204319
  step := fun s => s.push 0x20431a (s.g 5)
  guard := fun s P => StackSlot s P
  sound := by
    intro r k root P s o h map u g
    exact u.push g (Low.push o h (by rw [u.regs]) (u.cell g.cell) 0x55 (by unfold PushOpcode; decide) b204319) (u.regs _)

def i20431a : Site where
  pc := 0x20431a
  step := fun s => s.set 0x20431d 5 ((s.g 4))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x20431d
      (mov_r64_r64_effect_step 0x20431a 0x48 0xe5 (by decide) (by decide))
      (mov_r64_r64_effect_exact 0x20431a 0x48 0xe5 (by decide) (by decide))
      h.pc b20431a rfl rfl
    have z : Changed r k root 0x20431d 5 ((reg (stage r k) 4)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 5,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i20431d : Site where
  pc := 0x20431d
  step := fun s => s.push 0x20431f (s.g 14)
  guard := fun s P => StackSlot s P
  sound := by
    intro r k root P s o h map u g
    exact u.push g (Low.pushHi o h (by rw [u.regs]) (u.cell g.cell) 0x56 (by unfold PushOpcode; decide) b20431d) (u.regs _)

def i20431f : Site where
  pc := 0x20431f
  step := fun s => s.push 0x204320 (s.g 3)
  guard := fun s P => StackSlot s P
  sound := by
    intro r k root P s o h map u g
    exact u.push g (Low.push o h (by rw [u.regs]) (u.cell g.cell) 0x53 (by unfold PushOpcode; decide) b20431f) (u.regs _)

def i204320 : Site where
  pc := 0x204320
  step := fun s => s.set 0x204324 4 ((s.g 4) - (0x10#64))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204324
      (sub_r64_imm8_effect_step 0x204320 0x48 0xec 0x10 (by decide) (by decide) (by decide))
      (sub_r64_imm8_effect_exact 0x204320 0x48 0xec 0x10 (by decide) (by decide) (by decide))
      h.pc b204320 rfl rfl
    have z : Changed r k root 0x204324 4 ((reg (stage r k) 4) - (0x10#64)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 4,.flags,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i204324 : Site where
  pc := 0x204324
  step := fun s => s.set 0x204327 3 ((s.g 7))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204327
      (mov_r64_r64_effect_step 0x204324 0x48 0xfb (by decide) (by decide))
      (mov_r64_r64_effect_exact 0x204324 0x48 0xfb (by decide) (by decide))
      h.pc b204324 rfl rfl
    have z : Changed r k root 0x204327 3 ((reg (stage r k) 7)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 3,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i204327 : Site where
  pc := 0x204327
  step := fun s => s.set 0x20432a 14 ((s.g 2))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x20432a
      (mov_r64_r64_effect_step 0x204327 0x49 0xd6 (by decide) (by decide))
      (mov_r64_r64_effect_exact 0x204327 0x49 0xd6 (by decide) (by decide))
      h.pc b204327 rfl rfl
    have z : Changed r k root 0x20432a 14 ((reg (stage r k) 2)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 14,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i20432a : Site where
  pc := 0x20432a
  step := fun s => s.set 0x20432e 1 ((s.g 5 + 0xffffffffffffffe8))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x20432e
      (lea_r64_effect_step 0x20432a 0x48 (by decide) 1 (.base 5 (.d8 0xe8)) (by decide) (by decide) (by decide))
      (lea_r64_effect_exact 0x20432a 0x48 (by decide) 1 (.base 5 (.d8 0xe8)) (by decide) (by decide) (by decide))
      h.pc b20432a rfl rfl
    have z : Changed r k root 0x20432e 1 ((reg (stage r k) 5 + 0xffffffffffffffe8)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i20432e : Site where
  pc := 0x20432e
  step := fun s => s.set 0x204332 8 ((s.g 5 + 0xffffffffffffffec))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204332
      (lea_r64_effect_step 0x20432e 0x4c (by decide) 0 (.base 5 (.d8 0xec)) (by decide) (by decide) (by decide))
      (lea_r64_effect_exact 0x20432e 0x4c (by decide) 0 (.base 5 (.d8 0xec)) (by decide) (by decide) (by decide))
      h.pc b20432e rfl rfl
    have z : Changed r k root 0x204332 8 ((reg (stage r k) 5 + 0xffffffffffffffec)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 8,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i204332 : Site where
  pc := 0x204332
  step := fun s => s.set 0x204337 2 (((0x629300#32)).setWidth 64)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204337
      (mov_r32_imm32_effect_step 0x204332 0xba (by unfold MovImmOpcode; decide) 0x629300)
      (mov_r32_imm32_effect_exact 0x204332 0xba (by unfold MovImmOpcode; decide) 0x629300)
      h.pc b204332 rfl rfl
    have z : Changed r k root 0x204337 2 (((0x629300#32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl)
    exact u.change z (rfl)

def i204337 : Site where
  pc := 0x204337
  step := fun s => s.set 0x20433d 9 (((0x629400#32)).setWidth 64)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x20433d
      (mov_r32_imm32_rex_effect_step 0x204337 0x41 0xb9 (by decide) (by unfold MovImmOpcode; decide) 0x629400)
      (mov_r32_imm32_rex_effect_exact 0x204337 0x41 0xb9 (by decide) (by unfold MovImmOpcode; decide) 0x629400)
      h.pc b204337 rfl rfl
    have z : Changed r k root 0x20433d 9 (((0x629400#32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 9,.rip]; simp; exact ne) rfl)
    exact u.change z (rfl)

def i20433d : Site where
  pc := 0x20433d
  step := fun s => s.push 0x203f10 0x204342
  guard := fun s P => StackSlot s P
  sound := by
    intro r k root P s o h map u g
    exact u.push g (call o h (by rw [u.regs]) (u.cell g.cell) 0xfffffbce b20433d (by decide)) rfl

def i204342 : Site where
  pc := 0x204342
  step := fun s => (s.go 0x204345).signal 4 ((((s.g 0) &&& (s.g 0)) == 0))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204345
      (test_r64_r64_effect_step 0x204342 0x48 0xc0 (by decide) (by decide))
      (test_r64_r64_effect_exact 0x204342 0x48 0xc0 (by decide) (by decide))
      h.pc b204342 rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    have f : (flags t).ZF = (((reg (stage r k) 0) &&& (reg (stage r k) 0)) == 0) := e.flags.2.2.2.1
    refine signal (u.keep z) ?_
    rw [cc,(Fetched.result edge o).next o]
    change (flags t).ZF = _
    rw [f]
    exact (by rw [u.regs])

def i204345 : Site where
  pc := 0x204345
  step := fun s => s.go (if s.bit then 0x204358 else 0x204347)
  guard := fun s _ => s.test = 4
  sound := by
    intro r k root P s o h map u g
    exact u.keep (cond8 o h 4 0x11 s.bit (u.cond g (by decide)) b204345 (by decide))

def i204347 : Site where
  pc := 0x204347
  step := fun s => s.set 0x20434b 4 ((s.g 4) + (0x10#64))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x20434b
      (add_r64_imm8_effect_step 0x204347 0x48 0xc4 0x10 (by decide) (by decide) (by decide))
      (add_r64_imm8_effect_exact 0x204347 0x48 0xc4 0x10 (by decide) (by decide) (by decide))
      h.pc b204347 rfl rfl
    have z : Changed r k root 0x20434b 4 ((reg (stage r k) 4) + (0x10#64)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 4,.flags,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i20434b : Site where
  pc := 0x20434b
  step := fun s => s.pop 0x20434c 3
  guard := fun s _ => Cell s.ram (s.g 4)
  sound := by
    intro r k root P s o h map u g
    exact u.pop (Low.pop o h (u.regs 4) (u.top g) 0x5b (by unfold PopOpcode; decide) (by decide) b20434b)

def i20434c : Site where
  pc := 0x20434c
  step := fun s => s.pop 0x20434e 14
  guard := fun s _ => Cell s.ram (s.g 4)
  sound := by
    intro r k root P s o h map u g
    exact u.pop (Low.popHi o h (u.regs 4) (u.top g) 0x5e (by unfold PopOpcode; decide) (by decide) b20434c)

def i20434e : Site where
  pc := 0x20434e
  step := fun s => s.pop 0x20434f 5
  guard := fun s _ => Cell s.ram (s.g 4)
  sound := by
    intro r k root P s o h map u g
    exact u.pop (Low.pop o h (u.regs 4) (u.top g) 0x5d (by unfold PopOpcode; decide) (by decide) b20434e)

def i20434f : Site where
  pc := 0x20434f
  step := fun s => s.set (memLoad s.ram (s.g 4) 64) 4 (s.g 4 + 8)
  guard := fun s _ => Cell s.ram (s.g 4) ∧ (memLoad s.ram (s.g 4) 64).toNat < 2^32
  sound := by
    intro r k root P s o h map u g
    exact u.change (leave o h (u.regs 4) (u.top g.1) g.2 b20434f) rfl

def i204358 : Site where
  pc := 0x204358
  step := fun s => s.set 0x20435b 0 (((memLoad s.ram (s.g 5 + 0xffffffffffffffec) 32)).setWidth 64)
  guard := fun s _ => Readable s (s.g 5 + 0xffffffffffffffec) 4
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 5 (.d8 0xec)).addr (stage r k) 0x20435b = s.g 5 + 0xffffffffffffffec := by
      change reg (stage r k) 5 + 0xffffffffffffffec = _
      exact (by rw [u.regs])
    have rd := (u.backed g).busData
    rw [←addr] at rd
    obtain ⟨t,edge,e⟩ := plain h 0x20435b
      (mov_r32_m32_low_effect_step_data 0x204358 0 (.base 5 (.d8 0xec)) (by decide) (by decide) (by decide))
      (mov_r32_m32_low_effect_exact_data 0x204358 0 (.base 5 (.d8 0xec)) (by decide) (by decide) (by decide))
      ⟨h.pc,rd.limit,rd⟩ b204358 rfl rfl
    have z : Changed r k root 0x20435b 0 (((memLoad (stage r k).external ((AddrMode.base 5 (.d8 0xec)).addr (stage r k) 0x20435b) 32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [Backed.load (n := 32) rd,stage_ram,addr,u.load 32 g])

def i20435b : Site where
  pc := 0x20435b
  step := fun s => s.set 0x204360 1 (((0xffffffff#32)).setWidth 64)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204360
      (mov_r32_imm32_effect_step 0x20435b 0xb9 (by unfold MovImmOpcode; decide) 0xffffffff)
      (mov_r32_imm32_effect_exact 0x20435b 0xb9 (by unfold MovImmOpcode; decide) 0xffffffff)
      h.pc b20435b rfl rfl
    have z : Changed r k root 0x204360 1 (((0xffffffff#32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl)
    exact u.change z (rfl)

def i204360 : Site where
  pc := 0x204360
  step := fun s => (s.go 0x204363).signal 4 (condHolds 4 (cmpSpec (s.g 0) (s.g 1)))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204363
      (cmp_r64_r64_effect_step 0x204360 0x48 0xc8 (by decide) (by decide))
      (cmp_r64_r64_effect_exact 0x204360 0x48 0xc8 (by decide) (by decide))
      h.pc b204360 rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    have f : flags t = cmpSpec (reg (stage r k) 0) (reg (stage r k) 1) := exactFlags e.flags
    refine signal (u.keep z) ?_
    rw [cc,(Fetched.result edge o).next o]
    change condHolds 4 (flags t) = _
    rw [f]
    exact (by rw [u.regs,u.regs])

def i204363 : Site where
  pc := 0x204363
  step := fun s => s.go (if s.bit then 0x2043a1 else 0x204365)
  guard := fun s _ => s.test = 4
  sound := by
    intro r k root P s o h map u g
    exact u.keep (cond8 o h 4 0x3c s.bit (u.cond g (by decide)) b204363 (by decide))

def i204365 : Site where
  pc := 0x204365
  step := fun s => s.set 0x20436c 1 (BitVec.ofInt 64 ((s.g 0).toInt * (0x2068#64).toInt))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x20436c
      (imul_r64_r64_imm32_effect_step 0x204365 0x48 (by decide) 0xc8 (by decide) 0x2068)
      (imul_r64_r64_imm32_effect_exact 0x204365 0x48 (by decide) 0xc8 (by decide) 0x2068)
      h.pc b204365 rfl rfl
    have z : Changed r k root 0x20436c 1 (BitVec.ofInt 64 ((reg (stage r k) 0).toInt * (0x2068#64).toInt)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 1,.flags,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i20436c : Site where
  pc := 0x20436c
  step := fun s => s.set 0x204372 2 (((memLoad s.ram (s.g 1 + 0x222af4) 32)).setWidth 64)
  guard := fun s _ => Readable s (s.g 1 + 0x222af4) 4
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 1 (.d32 0x222af4)).addr (stage r k) 0x204372 = s.g 1 + 0x222af4 := by
      change reg (stage r k) 1 + 0x222af4 = _
      exact (by rw [u.regs])
    have rd := (u.backed g).busData
    rw [←addr] at rd
    obtain ⟨t,edge,e⟩ := plain h 0x204372
      (mov_r32_m32_low_effect_step_data 0x20436c 2 (.base 1 (.d32 0x222af4)) (by decide) (by decide) (by decide))
      (mov_r32_m32_low_effect_exact_data 0x20436c 2 (.base 1 (.d32 0x222af4)) (by decide) (by decide) (by decide))
      ⟨h.pc,rd.limit,rd⟩ b20436c rfl rfl
    have z : Changed r k root 0x204372 2 (((memLoad (stage r k).external ((AddrMode.base 1 (.d32 0x222af4)).addr (stage r k) 0x204372) 32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [Backed.load (n := 32) rd,stage_ram,addr,u.load 32 g])

def i204372 : Site where
  pc := 0x204372
  step := fun s => s.set 0x204379 0 ((0xffffffffffffffff#64))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204379
      (mov_r64_imm32_effect_step 0x204372 0x48 0xc0 (by decide) (by decide) (by decide) 0xffffffff)
      (mov_r64_imm32_effect_exact 0x204372 0x48 0xc0 (by decide) (by decide) (by decide) 0xffffffff)
      h.pc b204372 rfl rfl
    have z : Changed r k root 0x204379 0 ((0xffffffffffffffff#64)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl)
    exact u.change z (rfl)

def i204379 : Site where
  pc := 0x204379
  step := fun s => (s.go 0x20437f).signal 4 (condHolds 4 (cmpSpec ((s.g 2).setWidth 32) (memLoad s.ram (s.g 3 + 0x2bc) 32)))
  guard := fun s _ => Readable s (s.g 3 + 0x2bc) 4
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 3 (.d32 0x2bc)).addr (stage r k) 0x20437f = s.g 3 + 0x2bc := by
      change reg (stage r k) 3 + 0x2bc = _
      exact (by rw [u.regs])
    have rd := (u.backed g).busData
    rw [←addr] at rd
    obtain ⟨t,edge,e⟩ := plain h 0x20437f
      (cmp_r32_m32_effect_step_data 0x204379 2 (.base 3 (.d32 0x2bc)) (by decide) (by decide) (by decide))
      (cmp_r32_m32_effect_exact_data 0x204379 2 (.base 3 (.d32 0x2bc)) (by decide) (by decide) (by decide))
      ⟨h.pc,rd.limit,rd⟩ b204379 rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    have f : flags t = cmpSpec ((reg (stage r k) 2).setWidth 32) (memLoad (stage r k).external ((AddrMode.base 3 (.d32 0x2bc)).addr (stage r k) 0x20437f) 32) := exactFlags e.flags
    refine signal (u.keep z) ?_
    rw [cc,(Fetched.result edge o).next o]
    change condHolds 4 (flags t) = _
    rw [f]
    exact (by rw [Backed.load (n := 32) rd,stage_ram,addr,u.load 32 g,u.regs])

def i20437f : Site where
  pc := 0x20437f
  step := fun s => s.go (if (!s.bit) then 0x204347 else 0x204381)
  guard := fun s _ => s.test = 4
  sound := by
    intro r k root P s o h map u g
    exact u.keep (cond8 o h 5 0xc6 (!s.bit) (u.ne g) b20437f (by decide))

def i204381 : Site where
  pc := 0x204381
  step := fun s => s.set 0x204386 0 (((0xf000#32)).setWidth 64)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204386
      (mov_r32_imm32_effect_step 0x204381 0xb8 (by unfold MovImmOpcode; decide) 0xf000)
      (mov_r32_imm32_effect_exact 0x204381 0xb8 (by unfold MovImmOpcode; decide) 0xf000)
      h.pc b204381 rfl rfl
    have z : Changed r k root 0x204386 0 (((0xf000#32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl)
    exact u.change z (rfl)

def i204386 : Site where
  pc := 0x204386
  step := fun s => s.set 0x20438c 0 ((((s.g 0).setWidth 32) &&& (memLoad s.ram (s.g 1 + 0x222af0) 32)).setWidth 64)
  guard := fun s _ => Readable s (s.g 1 + 0x222af0) 4
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 1 (.d32 0x222af0)).addr (stage r k) 0x20438c = s.g 1 + 0x222af0 := by
      change reg (stage r k) 1 + 0x222af0 = _
      exact (by rw [u.regs])
    have rd := (u.backed g).busData
    rw [←addr] at rd
    obtain ⟨t,edge,e⟩ := plain h 0x20438c
      (and_r32_m32_effect_step_data 0x204386 0 (.base 1 (.d32 0x222af0)) (by decide) (by decide) (by decide))
      (and_r32_m32_effect_exact_data 0x204386 0 (.base 1 (.d32 0x222af0)) (by decide) (by decide) (by decide))
      ⟨h.pc,rd.limit,rd⟩ b204386 rfl rfl
    have z : Changed r k root 0x20438c 0 ((((reg (stage r k) 0).setWidth 32) &&& (memLoad (stage r k).external ((AddrMode.base 1 (.d32 0x222af0)).addr (stage r k) 0x20438c) 32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [Backed.load (n := 32) rd,stage_ram,addr,u.load 32 g,u.regs])

def i20438c : Site where
  pc := 0x20438c
  step := fun s => s.set 0x204393 14 ((((s.g 14).setWidth 32) &&& (0x1ff#32)).setWidth 64)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204393
      (and_r32_imm32_rex_effect_step 0x20438c 0x41 0xe6 0x1ff (by decide) (by decide) (by decide))
      (and_r32_imm32_rex_effect_exact 0x20438c 0x41 0xe6 0x1ff (by decide) (by decide) (by decide))
      h.pc b20438c rfl rfl
    have z : Changed r k root 0x204393 14 ((((reg (stage r k) 14).setWidth 32) &&& (0x1ff#32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 14,.flags,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i204393 : Site where
  pc := 0x204393
  step := fun s => s.set 0x204396 14 ((((s.g 14).setWidth 32) ||| ((s.g 0).setWidth 32)).setWidth 64)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204396
      (or_r32_r32_rex_effect_step 0x204393 0x41 0xc6 (by decide) (by decide))
      (or_r32_r32_rex_effect_exact 0x204393 0x41 0xc6 (by decide) (by decide))
      h.pc b204393 rfl rfl
    have z : Changed r k root 0x204396 14 ((((reg (stage r k) 14).setWidth 32) ||| ((reg (stage r k) 0).setWidth 32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 14,.flags,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs,u.regs])

def i204396 : Site where
  pc := 0x204396
  step := fun s => s.write 0x20439d (s.g 1 + 0x222af0) ((s.g 14).setWidth 32)
  guard := fun s P => WritableBytes s (s.g 1 + 0x222af0) 4 P
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 1 (.d32 0x222af0)).addr (stage r k) 0x20439d = s.g 1 + 0x222af0 := by
      change reg (stage r k) 1 + 0x222af0 = _
      exact (by rw [u.regs])
    have wr := u.writeOk g
    rw [←stage_ram,←addr] at wr
    obtain ⟨t,st⟩ := store h 0x20439d ((reg (stage r k) 14).setWidth 32) wr
      (mov_m32_r32_effect_step_data 0x204396 0x44 (by decide) 6 (.base 1 (.d32 0x222af0)) (by decide) (by decide) (by decide))
      (mov_m32_r32_effect_exact_data 0x204396 0x44 (by decide) 6 (.base 1 (.d32 0x222af0)) (by decide) (by decide) (by decide))
      ⟨h.pc,wr.valid root⟩ b204396 (by exact Lift.applyWrites_mem_external _ _ _) rfl
      (by intro j; simp [movM32R32Effect])
    rw [addr] at st
    exact u.store g o h.covered st (by rw [u.regs])

def i20439d : Site where
  pc := 0x20439d
  step := fun s => s.set 0x20439f 0 ((((s.g 0).setWidth 32) ^^^ ((s.g 0).setWidth 32)).setWidth 64)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x20439f
      (xor_r32_r32_effect_step 0x20439d 0xc0 (by decide))
      (xor_r32_r32_effect_exact 0x20439d 0xc0 (by decide))
      h.pc b20439d rfl rfl
    have z : Changed r k root 0x20439f 0 ((((reg (stage r k) 0).setWidth 32) ^^^ ((reg (stage r k) 0).setWidth 32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i20439f : Site where
  pc := 0x20439f
  step := fun s => s.go 0x204347
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    exact u.keep (jump8 o h 0xa6 b20439f (by decide))

def i2043a1 : Site where
  pc := 0x2043a1
  step := fun s => s.set 0x2043a8 0 ((0xfffffffffffffffe#64))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x2043a8
      (mov_r64_imm32_effect_step 0x2043a1 0x48 0xc0 (by decide) (by decide) (by decide) 0xfffffffe)
      (mov_r64_imm32_effect_exact 0x2043a1 0x48 0xc0 (by decide) (by decide) (by decide) 0xfffffffe)
      h.pc b2043a1 rfl rfl
    have z : Changed r k root 0x2043a8 0 ((0xfffffffffffffffe#64)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl)
    exact u.change z (rfl)

def i2043a8 : Site where
  pc := 0x2043a8
  step := fun s => s.go 0x204347
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    exact u.keep (jump8 o h 0x9d b2043a8 (by decide))

def i2043b0 : Site where
  pc := 0x2043b0
  step := fun s => (s.go 0x2043b7).signal 4 (condHolds 4 (cmpSpec (memLoad s.ram (s.g 7 + 0x2c4) 32) (0x0#32)))
  guard := fun s _ => Readable s (s.g 7 + 0x2c4) 4
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 7 (.d32 0x2c4)).addr (stage r k) 0x2043b7 = s.g 7 + 0x2c4 := by
      change reg (stage r k) 7 + 0x2c4 = _
      exact (by rw [u.regs])
    have rd := (u.backed g).busData
    rw [←addr] at rd
    obtain ⟨t,edge,e⟩ := plain h 0x2043b7
      (cmp_m32_imm8_effect_step_data 0x2043b0 (.base 7 (.d32 0x2c4)) (by decide) (by decide) (by decide) 0x0)
      (cmp_m32_imm8_effect_exact_data 0x2043b0 (.base 7 (.d32 0x2c4)) (by decide) (by decide) (by decide) 0x0)
      ⟨h.pc,rd.limit,rd⟩ b2043b0 rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    have f : flags t = cmpSpec (memLoad (stage r k).external ((AddrMode.base 7 (.d32 0x2c4)).addr (stage r k) 0x2043b7) 32) (0x0#32) := exactFlags e.flags
    refine signal (u.keep z) ?_
    rw [cc,(Fetched.result edge o).next o]
    change condHolds 4 (flags t) = _
    rw [f]
    exact (by rw [Backed.load (n := 32) rd,stage_ram,addr,u.load 32 g])

def i2043b7 : Site where
  pc := 0x2043b7
  step := fun s => s.go (if s.bit then 0x204595 else 0x2043bd)
  guard := fun s _ => s.test = 4
  sound := by
    intro r k root P s o h map u g
    exact u.keep (cond32 o h 4 0x1d8 s.bit (u.cond g (by decide)) b2043b7 (by decide))

def i2043bd : Site where
  pc := 0x2043bd
  step := fun s => s.push 0x2043be (s.g 5)
  guard := fun s P => StackSlot s P
  sound := by
    intro r k root P s o h map u g
    exact u.push g (Low.push o h (by rw [u.regs]) (u.cell g.cell) 0x55 (by unfold PushOpcode; decide) b2043bd) (u.regs _)

def i2043be : Site where
  pc := 0x2043be
  step := fun s => s.set 0x2043c1 5 ((s.g 4))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x2043c1
      (mov_r64_r64_effect_step 0x2043be 0x48 0xe5 (by decide) (by decide))
      (mov_r64_r64_effect_exact 0x2043be 0x48 0xe5 (by decide) (by decide))
      h.pc b2043be rfl rfl
    have z : Changed r k root 0x2043c1 5 ((reg (stage r k) 4)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 5,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i2043c1 : Site where
  pc := 0x2043c1
  step := fun s => s.push 0x2043c3 (s.g 15)
  guard := fun s P => StackSlot s P
  sound := by
    intro r k root P s o h map u g
    exact u.push g (Low.pushHi o h (by rw [u.regs]) (u.cell g.cell) 0x57 (by unfold PushOpcode; decide) b2043c1) (u.regs _)

def i2043c3 : Site where
  pc := 0x2043c3
  step := fun s => s.push 0x2043c5 (s.g 14)
  guard := fun s P => StackSlot s P
  sound := by
    intro r k root P s o h map u g
    exact u.push g (Low.pushHi o h (by rw [u.regs]) (u.cell g.cell) 0x56 (by unfold PushOpcode; decide) b2043c3) (u.regs _)

def i2043c5 : Site where
  pc := 0x2043c5
  step := fun s => s.push 0x2043c7 (s.g 13)
  guard := fun s P => StackSlot s P
  sound := by
    intro r k root P s o h map u g
    exact u.push g (Low.pushHi o h (by rw [u.regs]) (u.cell g.cell) 0x55 (by unfold PushOpcode; decide) b2043c5) (u.regs _)

def i2043c7 : Site where
  pc := 0x2043c7
  step := fun s => s.push 0x2043c9 (s.g 12)
  guard := fun s P => StackSlot s P
  sound := by
    intro r k root P s o h map u g
    exact u.push g (Low.pushHi o h (by rw [u.regs]) (u.cell g.cell) 0x54 (by unfold PushOpcode; decide) b2043c7) (u.regs _)

def i2043c9 : Site where
  pc := 0x2043c9
  step := fun s => s.push 0x2043ca (s.g 3)
  guard := fun s P => StackSlot s P
  sound := by
    intro r k root P s o h map u g
    exact u.push g (Low.push o h (by rw [u.regs]) (u.cell g.cell) 0x53 (by unfold PushOpcode; decide) b2043c9) (u.regs _)

def i2043ca : Site where
  pc := 0x2043ca
  step := fun s => s.set 0x2043ce 4 ((s.g 4) - (0x28#64))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x2043ce
      (sub_r64_imm8_effect_step 0x2043ca 0x48 0xec 0x28 (by decide) (by decide) (by decide))
      (sub_r64_imm8_effect_exact 0x2043ca 0x48 0xec 0x28 (by decide) (by decide) (by decide))
      h.pc b2043ca rfl rfl
    have z : Changed r k root 0x2043ce 4 ((reg (stage r k) 4) - (0x28#64)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 4,.flags,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i2043ce : Site where
  pc := 0x2043ce
  step := fun s => s.set 0x2043d1 15 ((s.g 1))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x2043d1
      (mov_r64_r64_effect_step 0x2043ce 0x49 0xcf (by decide) (by decide))
      (mov_r64_r64_effect_exact 0x2043ce 0x49 0xcf (by decide) (by decide))
      h.pc b2043ce rfl rfl
    have z : Changed r k root 0x2043d1 15 ((reg (stage r k) 1)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 15,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i2043d1 : Site where
  pc := 0x2043d1
  step := fun s => s.write 0x2043d5 (s.g 5 + 0xffffffffffffffc0) (s.g 2)
  guard := fun s P => WritableBytes s (s.g 5 + 0xffffffffffffffc0) 8 P
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 5 (.d8 0xc0)).addr (stage r k) 0x2043d5 = s.g 5 + 0xffffffffffffffc0 := by
      change reg (stage r k) 5 + 0xffffffffffffffc0 = _
      exact (by rw [u.regs])
    have wr := u.writeOk g
    rw [←stage_ram,←addr] at wr
    obtain ⟨t,st⟩ := store h 0x2043d5 (reg (stage r k) 2) wr
      (mov_m64_r64_effect_step_data 0x2043d1 0x48 (by decide) 2 (.base 5 (.d8 0xc0)) (by decide) (by decide) (by decide))
      (mov_m64_r64_effect_exact_data 0x2043d1 0x48 (by decide) 2 (.base 5 (.d8 0xc0)) (by decide) (by decide) (by decide))
      ⟨h.pc,wr.valid root⟩ b2043d1 (by exact Lift.applyWrites_mem_external _ _ _) rfl
      (by intro j; simp [movM64R64Effect])
    rw [addr] at st
    exact u.store g o h.covered st (by rw [u.regs])

def i2043d5 : Site where
  pc := 0x2043d5
  step := fun s => s.set 0x2043d9 2 ((s.g 5 + 0xffffffffffffffd0))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x2043d9
      (lea_r64_effect_step 0x2043d5 0x48 (by decide) 2 (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide))
      (lea_r64_effect_exact 0x2043d5 0x48 (by decide) 2 (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide))
      h.pc b2043d5 rfl rfl
    have z : Changed r k root 0x2043d9 2 ((reg (stage r k) 5 + 0xffffffffffffffd0)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i2043d9 : Site where
  pc := 0x2043d9
  step := fun s => s.set 0x2043dc 3 ((s.g 7))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x2043dc
      (mov_r64_r64_effect_step 0x2043d9 0x48 0xfb (by decide) (by decide))
      (mov_r64_r64_effect_exact 0x2043d9 0x48 0xfb (by decide) (by decide))
      h.pc b2043d9 rfl rfl
    have z : Changed r k root 0x2043dc 3 ((reg (stage r k) 7)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 3,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i2043dc : Site where
  pc := 0x2043dc
  step := fun s => s.push 0x2020e0 0x2043e1
  guard := fun s P => StackSlot s P
  sound := by
    intro r k root P s o h map u g
    exact u.push g (call o h (by rw [u.regs]) (u.cell g.cell) 0xffffdcff b2043dc (by decide)) rfl

def i2043e1 : Site where
  pc := 0x2043e1
  step := fun s => (s.go 0x2043e4).signal 4 ((((s.g 0) &&& (s.g 0)) == 0))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x2043e4
      (test_r64_r64_effect_step 0x2043e1 0x48 0xc0 (by decide) (by decide))
      (test_r64_r64_effect_exact 0x2043e1 0x48 0xc0 (by decide) (by decide))
      h.pc b2043e1 rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    have f : (flags t).ZF = (((reg (stage r k) 0) &&& (reg (stage r k) 0)) == 0) := e.flags.2.2.2.1
    refine signal (u.keep z) ?_
    rw [cc,(Fetched.result edge o).next o]
    change (flags t).ZF = _
    rw [f]
    exact (by rw [u.regs])

def i2043e4 : Site where
  pc := 0x2043e4
  step := fun s => s.go (if (!s.bit) then 0x2045d4 else 0x2043ea)
  guard := fun s _ => s.test = 4
  sound := by
    intro r k root P s o h map u g
    exact u.keep (cond32 o h 5 0x1ea (!s.bit) (u.ne g) b2043e4 (by decide))

def i2043ea : Site where
  pc := 0x2043ea
  step := fun s => s.set 0x2043ee 1 ((memLoad s.ram (s.g 5 + 0xffffffffffffffd0) 64))
  guard := fun s _ => Readable s (s.g 5 + 0xffffffffffffffd0) 8
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 5 (.d8 0xd0)).addr (stage r k) 0x2043ee = s.g 5 + 0xffffffffffffffd0 := by
      change reg (stage r k) 5 + 0xffffffffffffffd0 = _
      exact (by rw [u.regs])
    have rd := (u.backed g).busData
    rw [←addr] at rd
    obtain ⟨t,edge,e⟩ := plain h 0x2043ee
      (mov_r64_m64_effect_step_data 0x2043ea 0x48 (by decide) 1 (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide))
      (mov_r64_m64_effect_exact_data 0x2043ea 0x48 (by decide) 1 (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide))
      ⟨h.pc,rd.limit,rd⟩ b2043ea rfl rfl
    have z : Changed r k root 0x2043ee 1 ((memLoad (stage r k).external ((AddrMode.base 5 (.d8 0xd0)).addr (stage r k) 0x2043ee) 64)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [Backed.load (n := 64) rd,stage_ram,addr,u.load 64 g])

def i2043ee : Site where
  pc := 0x2043ee
  step := fun s => s.set 0x2043f5 0 ((0xffffffffffffffec#64))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x2043f5
      (mov_r64_imm32_effect_step 0x2043ee 0x48 0xc0 (by decide) (by decide) (by decide) 0xffffffec)
      (mov_r64_imm32_effect_exact 0x2043ee 0x48 0xc0 (by decide) (by decide) (by decide) 0xffffffec)
      h.pc b2043ee rfl rfl
    have z : Changed r k root 0x2043f5 0 ((0xffffffffffffffec#64)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl)
    exact u.change z (rfl)

def i2043f5 : Site where
  pc := 0x2043f5
  step := fun s => (s.go 0x2043f9).signal 4 (condHolds 4 (cmpSpec (memLoad s.ram (s.g 1 + 0x4) 32) (0x2#32)))
  guard := fun s _ => Readable s (s.g 1 + 0x4) 4
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 1 (.d8 0x4)).addr (stage r k) 0x2043f9 = s.g 1 + 0x4 := by
      change reg (stage r k) 1 + 0x4 = _
      exact (by rw [u.regs])
    have rd := (u.backed g).busData
    rw [←addr] at rd
    obtain ⟨t,edge,e⟩ := plain h 0x2043f9
      (cmp_m32_imm8_effect_step_data 0x2043f5 (.base 1 (.d8 0x4)) (by decide) (by decide) (by decide) 0x2)
      (cmp_m32_imm8_effect_exact_data 0x2043f5 (.base 1 (.d8 0x4)) (by decide) (by decide) (by decide) 0x2)
      ⟨h.pc,rd.limit,rd⟩ b2043f5 rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    have f : flags t = cmpSpec (memLoad (stage r k).external ((AddrMode.base 1 (.d8 0x4)).addr (stage r k) 0x2043f9) 32) (0x2#32) := exactFlags e.flags
    refine signal (u.keep z) ?_
    rw [cc,(Fetched.result edge o).next o]
    change condHolds 4 (flags t) = _
    rw [f]
    exact (by rw [Backed.load (n := 32) rd,stage_ram,addr,u.load 32 g])

def i2043f9 : Site where
  pc := 0x2043f9
  step := fun s => s.go (if (!s.bit) then 0x2045d4 else 0x2043ff)
  guard := fun s _ => s.test = 4
  sound := by
    intro r k root P s o h map u g
    exact u.keep (cond32 o h 5 0x1d5 (!s.bit) (u.ne g) b2043f9 (by decide))

def i2043ff : Site where
  pc := 0x2043ff
  step := fun s => s.set 0x204406 0 ((0xffffffffffffffea#64))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204406
      (mov_r64_imm32_effect_step 0x2043ff 0x48 0xc0 (by decide) (by decide) (by decide) 0xffffffea)
      (mov_r64_imm32_effect_exact 0x2043ff 0x48 0xc0 (by decide) (by decide) (by decide) 0xffffffea)
      h.pc b2043ff rfl rfl
    have z : Changed r k root 0x204406 0 ((0xffffffffffffffea#64)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl)
    exact u.change z (rfl)

def i204406 : Site where
  pc := 0x204406
  step := fun s => (s.go 0x20440a).signal 2 (condHolds 2 (cmpSpec (s.g 15) (0x48#64)))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x20440a
      (cmp_r64_imm8_effect_step 0x204406 0x49 0xff 0x48 (by decide) (by decide) (by decide))
      (cmp_r64_imm8_effect_exact 0x204406 0x49 0xff 0x48 (by decide) (by decide) (by decide))
      h.pc b204406 rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    have f : flags t = cmpSpec (reg (stage r k) 15) (0x48#64) := exactFlags e.flags
    refine signal (u.keep z) ?_
    rw [cc,(Fetched.result edge o).next o]
    change condHolds 2 (flags t) = _
    rw [f]
    exact (by rw [u.regs])

def i20440a : Site where
  pc := 0x20440a
  step := fun s => s.go (if s.bit then 0x2045d4 else 0x204410)
  guard := fun s _ => s.test = 2
  sound := by
    intro r k root P s o h map u g
    exact u.keep (cond32 o h 2 0x1c4 s.bit (u.cond g (by decide)) b20440a (by decide))

def i204410 : Site where
  pc := 0x204410
  step := fun s => s.write 0x204414 (s.g 5 + 0xffffffffffffffc8) (s.g 3)
  guard := fun s P => WritableBytes s (s.g 5 + 0xffffffffffffffc8) 8 P
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 5 (.d8 0xc8)).addr (stage r k) 0x204414 = s.g 5 + 0xffffffffffffffc8 := by
      change reg (stage r k) 5 + 0xffffffffffffffc8 = _
      exact (by rw [u.regs])
    have wr := u.writeOk g
    rw [←stage_ram,←addr] at wr
    obtain ⟨t,st⟩ := store h 0x204414 (reg (stage r k) 3) wr
      (mov_m64_r64_effect_step_data 0x204410 0x48 (by decide) 3 (.base 5 (.d8 0xc8)) (by decide) (by decide) (by decide))
      (mov_m64_r64_effect_exact_data 0x204410 0x48 (by decide) 3 (.base 5 (.d8 0xc8)) (by decide) (by decide) (by decide))
      ⟨h.pc,wr.valid root⟩ b204410 (by exact Lift.applyWrites_mem_external _ _ _) rfl
      (by intro j; simp [movM64R64Effect])
    rw [addr] at st
    exact u.store g o h.covered st (by rw [u.regs])

def i204414 : Site where
  pc := 0x204414
  step := fun s => (s.go 0x20441b).signal 2 (condHolds 2 (cmpSpec (s.g 15) (0x1000#64)))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x20441b
      (cmp_r64_imm32_effect_step 0x204414 0x49 0xff 0x1000 (by decide) (by decide) (by decide))
      (cmp_r64_imm32_effect_exact 0x204414 0x49 0xff 0x1000 (by decide) (by decide) (by decide))
      h.pc b204414 rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    have f : flags t = cmpSpec (reg (stage r k) 15) (0x1000#64) := exactFlags e.flags
    refine signal (u.keep z) ?_
    rw [cc,(Fetched.result edge o).next o]
    change condHolds 2 (flags t) = _
    rw [f]
    exact (by rw [u.regs])

def i20441b : Site where
  pc := 0x20441b
  step := fun s => (s.set 0x204420 0 (((0x1000#32)).setWidth 64)).signal s.test s.bit
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204420
      (mov_r32_imm32_effect_step 0x20441b 0xb8 (by unfold MovImmOpcode; decide) 0x1000)
      (mov_r32_imm32_effect_exact 0x20441b 0xb8 (by unfold MovImmOpcode; decide) 0x1000)
      h.pc b20441b rfl rfl
    have z : Changed r k root 0x204420 0 (((0x1000#32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl)
    refine carry u (u.change z (rfl)) ?_
    rw [(Fetched.result edge o).next o]
    exact e.agrees.agree .flags (by simp) rfl

def i204420 : Site where
  pc := 0x204420
  step := fun s => s.set 0x204424 0 (if s.bit then (s.g 15) else (s.g 0))
  guard := fun s _ => s.test = 2
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204424
      (cmov_r64_r64_effect_step 0x204420 2 0x49 (by decide) 0xc7 (by decide) s.bit)
      (cmov_r64_r64_effect_exact 0x204420 2 0x49 (by decide) 0xc7 (by decide) s.bit)
      ⟨h.pc,(u.cond g (by decide))⟩ b204420 rfl rfl
    have z : Changed r k root 0x204424 0 (if s.bit then (reg (stage r k) 15) else (reg (stage r k) 0)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs,u.regs])

def i204424 : Site where
  pc := 0x204424
  step := fun s => s.set 0x20442e 2 ((0x38e38e38e38e38f#64))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x20442e
      (mov_r64_imm64_effect_step 0x204424 0x48 0xba (by decide) (by unfold MovImmOpcode; decide) 0x38e38e38e38e38f)
      (mov_r64_imm64_effect_exact 0x204424 0x48 0xba (by decide) (by unfold MovImmOpcode; decide) 0x38e38e38e38e38f)
      h.pc b204424 rfl rfl
    have z : Changed r k root 0x20442e 2 ((0x38e38e38e38e38f#64)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl)
    exact u.change z (rfl)

def i20442e : Site where
  pc := 0x20442e
  step := fun s => ⟨0x204431,put (put s.g 0 (mulResult (s.g 0) (s.g 2)).1) 2 (mulResult (s.g 0) (s.g 2)).2,s.ram,0,false⟩
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204431
      (mul_r64_effect_step 0x20442e 0x48 0xe2 (by decide) (by decide) (by decide))
      (mul_r64_effect_exact 0x20442e 0x48 0xe2 (by decide) (by decide) (by decide))
      h.pc b20442e rfl rfl
    have z := Fetched.advance edge o
    have lo : reg t 0 = (mulResult (reg (stage r k) 0) (reg (stage r k) 2)).1 := e.writes.1
    have hi : reg t 2 = (mulResult (reg (stage r k) 0) (reg (stage r k) 2)).2 := e.writes.2
    refine ⟨z.dest,⟨?_,u.same z.still,fun bad => False.elim (bad rfl)⟩,.plain z.still⟩
    intro d
    rw [Fetched.regs edge o]
    by_cases h2 : d = 2
    · subst d; rw [hi,u.regs,u.regs]; rfl
    by_cases h0 : d = 0
    · subst d; rw [lo,u.regs,u.regs]; rfl
    have hd : reg t d = reg (stage r k) d :=
      e.agrees.agree (.reg d) (by change _ ∉ [Component.reg 0,.reg 2,.flags,.rip]; simp; exact ⟨h0,h2⟩) rfl
    rw [hd,u.regs]
    simp only [put,ite_eq_right h0,ite_eq_right h2]

def i204431 : Site where
  pc := 0x204431
  step := fun s => s.write 0x204435 (s.g 5 + 0xffffffffffffffb8) (s.g 2)
  guard := fun s P => WritableBytes s (s.g 5 + 0xffffffffffffffb8) 8 P
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 5 (.d8 0xb8)).addr (stage r k) 0x204435 = s.g 5 + 0xffffffffffffffb8 := by
      change reg (stage r k) 5 + 0xffffffffffffffb8 = _
      exact (by rw [u.regs])
    have wr := u.writeOk g
    rw [←stage_ram,←addr] at wr
    obtain ⟨t,st⟩ := store h 0x204435 (reg (stage r k) 2) wr
      (mov_m64_r64_effect_step_data 0x204431 0x48 (by decide) 2 (.base 5 (.d8 0xb8)) (by decide) (by decide) (by decide))
      (mov_m64_r64_effect_exact_data 0x204431 0x48 (by decide) 2 (.base 5 (.d8 0xb8)) (by decide) (by decide) (by decide))
      ⟨h.pc,wr.valid root⟩ b204431 (by exact Lift.applyWrites_mem_external _ _ _) rfl
      (by intro j; simp [movM64R64Effect])
    rw [addr] at st
    exact u.store g o h.covered st (by rw [u.regs])

def i204435 : Site where
  pc := 0x204435
  step := fun s => s.set 0x204439 14 (((memLoad s.ram (s.g 1 + 0x8) 32)).setWidth 64)
  guard := fun s _ => Readable s (s.g 1 + 0x8) 4
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 1 (.d8 0x8)).addr (stage r k) 0x204439 = s.g 1 + 0x8 := by
      change reg (stage r k) 1 + 0x8 = _
      exact (by rw [u.regs])
    have rd := (u.backed g).busData
    rw [←addr] at rd
    obtain ⟨t,edge,e⟩ := plain h 0x204439
      (mov_r32_m32_effect_step_data 0x204435 0x44 (by decide) 6 (.base 1 (.d8 0x8)) (by decide) (by decide) (by decide))
      (mov_r32_m32_effect_exact_data 0x204435 0x44 (by decide) 6 (.base 1 (.d8 0x8)) (by decide) (by decide) (by decide))
      ⟨h.pc,rd.limit,rd⟩ b204435 rfl rfl
    have z : Changed r k root 0x204439 14 (((memLoad (stage r k).external ((AddrMode.base 1 (.d8 0x8)).addr (stage r k) 0x204439) 32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 14,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [Backed.load (n := 32) rd,stage_ram,addr,u.load 32 g])

def i204439 : Site where
  pc := 0x204439
  step := fun s => s.set 0x20443d 12 ((memLoad s.ram (s.g 1 + 0x10) 64))
  guard := fun s _ => Readable s (s.g 1 + 0x10) 8
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 1 (.d8 0x10)).addr (stage r k) 0x20443d = s.g 1 + 0x10 := by
      change reg (stage r k) 1 + 0x10 = _
      exact (by rw [u.regs])
    have rd := (u.backed g).busData
    rw [←addr] at rd
    obtain ⟨t,edge,e⟩ := plain h 0x20443d
      (mov_r64_m64_effect_step_data 0x204439 0x4c (by decide) 4 (.base 1 (.d8 0x10)) (by decide) (by decide) (by decide))
      (mov_r64_m64_effect_exact_data 0x204439 0x4c (by decide) 4 (.base 1 (.d8 0x10)) (by decide) (by decide) (by decide))
      ⟨h.pc,rd.limit,rd⟩ b204439 rfl rfl
    have z : Changed r k root 0x20443d 12 ((memLoad (stage r k).external ((AddrMode.base 1 (.d8 0x10)).addr (stage r k) 0x20443d) 64)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 12,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [Backed.load (n := 64) rd,stage_ram,addr,u.load 64 g])

def i20443d : Site where
  pc := 0x20443d
  step := fun s => s.set 0x20443f 7 ((((s.g 7).setWidth 32) ^^^ ((s.g 7).setWidth 32)).setWidth 64)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x20443f
      (xor_r32_r32_effect_step 0x20443d 0xff (by decide))
      (xor_r32_r32_effect_exact 0x20443d 0xff (by decide))
      h.pc b20443d rfl rfl
    have z : Changed r k root 0x20443f 7 ((((reg (stage r k) 7).setWidth 32) ^^^ ((reg (stage r k) 7).setWidth 32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 7,.flags,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i20443f : Site where
  pc := 0x20443f
  step := fun s => s.go 0x204461
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    exact u.keep (jump8 o h 0x20 b20443f (by decide))

def i204450 : Site where
  pc := 0x204450
  step := fun s => s.set 0x204454 7 ((memLoad s.ram (s.g 5 + 0xffffffffffffffb0) 64))
  guard := fun s _ => Readable s (s.g 5 + 0xffffffffffffffb0) 8
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 5 (.d8 0xb0)).addr (stage r k) 0x204454 = s.g 5 + 0xffffffffffffffb0 := by
      change reg (stage r k) 5 + 0xffffffffffffffb0 = _
      exact (by rw [u.regs])
    have rd := (u.backed g).busData
    rw [←addr] at rd
    obtain ⟨t,edge,e⟩ := plain h 0x204454
      (mov_r64_m64_effect_step_data 0x204450 0x48 (by decide) 7 (.base 5 (.d8 0xb0)) (by decide) (by decide) (by decide))
      (mov_r64_m64_effect_exact_data 0x204450 0x48 (by decide) 7 (.base 5 (.d8 0xb0)) (by decide) (by decide) (by decide))
      ⟨h.pc,rd.limit,rd⟩ b204450 rfl rfl
    have z : Changed r k root 0x204454 7 ((memLoad (stage r k).external ((AddrMode.base 5 (.d8 0xb0)).addr (stage r k) 0x204454) 64)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [Backed.load (n := 64) rd,stage_ram,addr,u.load 64 g])

def i204454 : Site where
  pc := 0x204454
  step := fun s => s.set 0x204457 7 ((s.g 7) + 1)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204457
      (inc_r64_effect_step 0x204454 0x48 0xc7 (by decide) (by decide) (by decide))
      (inc_r64_effect_exact 0x204454 0x48 0xc7 (by decide) (by decide) (by decide))
      h.pc b204454 rfl rfl
    have z : Changed r k root 0x204457 7 ((reg (stage r k) 7) + 1) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 7,.flags,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i204457 : Site where
  pc := 0x204457
  step := fun s => (s.go 0x20445b).signal 4 (condHolds 4 (cmpSpec ((s.g 15).setWidth 32) (0xffffffff#32)))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x20445b
      (cmp_r32_imm8_rex_effect_step 0x204457 0x41 0xff 0xff (by decide) (by decide) (by decide))
      (cmp_r32_imm8_rex_effect_exact 0x204457 0x41 0xff 0xff (by decide) (by decide) (by decide))
      h.pc b204457 rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    have f : flags t = cmpSpec ((reg (stage r k) 15).setWidth 32) (0xffffffff#32) := exactFlags e.flags
    refine signal (u.keep z) ?_
    rw [cc,(Fetched.result edge o).next o]
    change condHolds 4 (flags t) = _
    rw [f]
    exact (by rw [u.regs])

def i20445b : Site where
  pc := 0x20445b
  step := fun s => s.go (if s.bit then 0x20459d else 0x204461)
  guard := fun s _ => s.test = 4
  sound := by
    intro r k root P s o h map u g
    exact u.keep (cond32 o h 4 0x13c s.bit (u.cond g (by decide)) b20445b (by decide))

def i204461 : Site where
  pc := 0x204461
  step := fun s => (s.go 0x204465).signal 3 (condHolds 3 (cmpSpec (s.g 7) (memLoad s.ram (s.g 5 + 0xffffffffffffffb8) 64)))
  guard := fun s _ => Readable s (s.g 5 + 0xffffffffffffffb8) 8
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 5 (.d8 0xb8)).addr (stage r k) 0x204465 = s.g 5 + 0xffffffffffffffb8 := by
      change reg (stage r k) 5 + 0xffffffffffffffb8 = _
      exact (by rw [u.regs])
    have rd := (u.backed g).busData
    rw [←addr] at rd
    obtain ⟨t,edge,e⟩ := plain h 0x204465
      (cmp_r64_m64_effect_step_data 0x204461 0x48 (by decide) 7 (.base 5 (.d8 0xb8)) (by decide) (by decide) (by decide))
      (cmp_r64_m64_effect_exact_data 0x204461 0x48 (by decide) 7 (.base 5 (.d8 0xb8)) (by decide) (by decide) (by decide))
      ⟨h.pc,rd.limit,rd⟩ b204461 rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    have f : flags t = cmpSpec (reg (stage r k) 7) (memLoad (stage r k).external ((AddrMode.base 5 (.d8 0xb8)).addr (stage r k) 0x204465) 64) := exactFlags e.flags
    refine signal (u.keep z) ?_
    rw [cc,(Fetched.result edge o).next o]
    change condHolds 3 (flags t) = _
    rw [f]
    exact (by rw [Backed.load (n := 64) rd,stage_ram,addr,u.load 64 g,u.regs])

def i204465 : Site where
  pc := 0x204465
  step := fun s => s.go (if s.bit then 0x20459d else 0x20446b)
  guard := fun s _ => s.test = 3
  sound := by
    intro r k root P s o h map u g
    exact u.keep (cond32 o h 3 0x132 s.bit (u.cond g (by decide)) b204465 (by decide))

def i20446b : Site where
  pc := 0x20446b
  step := fun s => s.set 0x204471 15 (((0xffffffff#32)).setWidth 64)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204471
      (mov_r32_imm32_rex_effect_step 0x20446b 0x41 0xbf (by decide) (by unfold MovImmOpcode; decide) 0xffffffff)
      (mov_r32_imm32_rex_effect_exact 0x20446b 0x41 0xbf (by decide) (by unfold MovImmOpcode; decide) 0xffffffff)
      h.pc b20446b rfl rfl
    have z : Changed r k root 0x204471 15 (((0xffffffff#32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 15,.rip]; simp; exact ne) rfl)
    exact u.change z (rfl)

def i204471 : Site where
  pc := 0x204471
  step := fun s => s.set 0x204478 0 ((0xffffffffffdfb868#64))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204478
      (mov_r64_imm32_effect_step 0x204471 0x48 0xc0 (by decide) (by decide) (by decide) 0xffdfb868)
      (mov_r64_imm32_effect_exact 0x204471 0x48 0xc0 (by decide) (by decide) (by decide) 0xffdfb868)
      h.pc b204471 rfl rfl
    have z : Changed r k root 0x204478 0 ((0xffffffffffdfb868#64)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl)
    exact u.change z (rfl)

def i204478 : Site where
  pc := 0x204478
  step := fun s => s.set 0x20447d 1 (((0x1#32)).setWidth 64)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x20447d
      (mov_r32_imm32_effect_step 0x204478 0xb9 (by unfold MovImmOpcode; decide) 0x1)
      (mov_r32_imm32_effect_exact 0x204478 0xb9 (by unfold MovImmOpcode; decide) 0x1)
      h.pc b204478 rfl rfl
    have z : Changed r k root 0x20447d 1 (((0x1#32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl)
    exact u.change z (rfl)

def i20447d : Site where
  pc := 0x20447d
  step := fun s => s.go 0x20449a
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    exact u.keep (jump8 o h 0x1b b20447d (by decide))

def i20447f : Site where
  pc := 0x20447f
  step := fun s => s.set 0x204482 15 ((((s.g 1).setWidth 32)).setWidth 64)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204482
      (mov_r32_r32_rex_effect_step 0x20447f 0x41 0xcf (by decide) (by decide))
      (mov_r32_r32_rex_effect_exact 0x20447f 0x41 0xcf (by decide) (by decide))
      h.pc b20447f rfl rfl
    have z : Changed r k root 0x204482 15 ((((reg (stage r k) 1).setWidth 32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 15,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i204482 : Site where
  pc := 0x204482
  step := fun s => s.go 0x204490
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204490
      (nop_m_effect_step 0x204482 [0x66,0x66,0x66,0x66,0x66,0x2e] (by simp [NopPrefix] <;> decide) (by decide) (.sib 0 (some 0) 0 (.d32 0x0)) (by decide) (by decide) (by decide))
      (nop_m_effect_exact 0x204482 [0x66,0x66,0x66,0x66,0x66,0x2e] (by simp [NopPrefix] <;> decide) (by decide) (.sib 0 (some 0) 0 (.d32 0x0)) (by decide) (by decide) (by decide))
      h.pc b204482 rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    exact u.keep z

def i204490 : Site where
  pc := 0x204490
  step := fun s => s.set 0x204492 1 ((((s.g 1).setWidth 32) + 1).setWidth 64)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204492
      (inc_r32_effect_step 0x204490 0xc1 (by decide) (by decide))
      (inc_r32_effect_exact 0x204490 0xc1 (by decide) (by decide))
      h.pc b204490 rfl rfl
    have z : Changed r k root 0x204492 1 ((((reg (stage r k) 1).setWidth 32) + 1).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 1,.flags,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i204492 : Site where
  pc := 0x204492
  step := fun s => (s.set 0x204498 0 ((s.g 0) + (0x2068#64))).signal 4 (((s.g 0) + (0x2068#64) == 0))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204498
      (add_rax_imm32_effect_step 0x204492 0x48 0x2068 (by decide))
      (add_rax_imm32_effect_exact 0x204492 0x48 0x2068 (by decide))
      h.pc b204492 rfl rfl
    have z : Changed r k root 0x204498 0 ((reg (stage r k) 0) + (0x2068#64)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl)
    refine signal (u.change z (by rw [u.regs])) ?_
    rw [cc,(Fetched.result edge o).next o]
    have f : (flags t).ZF = ((reg (stage r k) 0) + (0x2068#64) == 0) := e.flags.2.2.2.1
    change (flags t).ZF = _
    rw [f]
    exact (by rw [u.regs])

def i204498 : Site where
  pc := 0x204498
  step := fun s => s.go (if s.bit then 0x2044e0 else 0x20449a)
  guard := fun s _ => s.test = 4
  sound := by
    intro r k root P s o h map u g
    exact u.keep (cond8 o h 4 0x46 s.bit (u.cond g (by decide)) b204498 (by decide))

def i20449a : Site where
  pc := 0x20449a
  step := fun s => s.set 0x2044a1 2 ((memLoad s.ram (s.g 0 + 0x4292e0) 64))
  guard := fun s _ => Readable s (s.g 0 + 0x4292e0) 8
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 0 (.d32 0x4292e0)).addr (stage r k) 0x2044a1 = s.g 0 + 0x4292e0 := by
      change reg (stage r k) 0 + 0x4292e0 = _
      exact (by rw [u.regs])
    have rd := (u.backed g).busData
    rw [←addr] at rd
    obtain ⟨t,edge,e⟩ := plain h 0x2044a1
      (mov_r64_m64_effect_step_data 0x20449a 0x48 (by decide) 2 (.base 0 (.d32 0x4292e0)) (by decide) (by decide) (by decide))
      (mov_r64_m64_effect_exact_data 0x20449a 0x48 (by decide) 2 (.base 0 (.d32 0x4292e0)) (by decide) (by decide) (by decide))
      ⟨h.pc,rd.limit,rd⟩ b20449a rfl rfl
    have z : Changed r k root 0x2044a1 2 ((memLoad (stage r k).external ((AddrMode.base 0 (.d32 0x4292e0)).addr (stage r k) 0x2044a1) 64)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [Backed.load (n := 64) rd,stage_ram,addr,u.load 64 g])

def i2044a1 : Site where
  pc := 0x2044a1
  step := fun s => (s.go 0x2044a4).signal 4 ((((s.g 2) &&& (s.g 2)) == 0))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x2044a4
      (test_r64_r64_effect_step 0x2044a1 0x48 0xd2 (by decide) (by decide))
      (test_r64_r64_effect_exact 0x2044a1 0x48 0xd2 (by decide) (by decide))
      h.pc b2044a1 rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    have f : (flags t).ZF = (((reg (stage r k) 2) &&& (reg (stage r k) 2)) == 0) := e.flags.2.2.2.1
    refine signal (u.keep z) ?_
    rw [cc,(Fetched.result edge o).next o]
    change (flags t).ZF = _
    rw [f]
    exact (by rw [u.regs])

def i2044a4 : Site where
  pc := 0x2044a4
  step := fun s => s.go (if s.bit then 0x204490 else 0x2044a6)
  guard := fun s _ => s.test = 4
  sound := by
    intro r k root P s o h map u g
    exact u.keep (cond8 o h 4 0xea s.bit (u.cond g (by decide)) b2044a4 (by decide))

def i2044a6 : Site where
  pc := 0x2044a6
  step := fun s => (s.go 0x2044ad).signal 4 (condHolds 4 (cmpSpec (memLoad s.ram (s.g 0 + 0x4292fc) 32) (0x0#32)))
  guard := fun s _ => Readable s (s.g 0 + 0x4292fc) 4
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 0 (.d32 0x4292fc)).addr (stage r k) 0x2044ad = s.g 0 + 0x4292fc := by
      change reg (stage r k) 0 + 0x4292fc = _
      exact (by rw [u.regs])
    have rd := (u.backed g).busData
    rw [←addr] at rd
    obtain ⟨t,edge,e⟩ := plain h 0x2044ad
      (cmp_m32_imm8_effect_step_data 0x2044a6 (.base 0 (.d32 0x4292fc)) (by decide) (by decide) (by decide) 0x0)
      (cmp_m32_imm8_effect_exact_data 0x2044a6 (.base 0 (.d32 0x4292fc)) (by decide) (by decide) (by decide) 0x0)
      ⟨h.pc,rd.limit,rd⟩ b2044a6 rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    have f : flags t = cmpSpec (memLoad (stage r k).external ((AddrMode.base 0 (.d32 0x4292fc)).addr (stage r k) 0x2044ad) 32) (0x0#32) := exactFlags e.flags
    refine signal (u.keep z) ?_
    rw [cc,(Fetched.result edge o).next o]
    change condHolds 4 (flags t) = _
    rw [f]
    exact (by rw [Backed.load (n := 32) rd,stage_ram,addr,u.load 32 g])

def i2044ad : Site where
  pc := 0x2044ad
  step := fun s => s.go (if s.bit then 0x204490 else 0x2044af)
  guard := fun s _ => s.test = 4
  sound := by
    intro r k root P s o h map u g
    exact u.keep (cond8 o h 4 0xe1 s.bit (u.cond g (by decide)) b2044ad (by decide))

def i2044af : Site where
  pc := 0x2044af
  step := fun s => (s.go 0x2044b6).signal 4 (condHolds 4 (cmpSpec (memLoad s.ram (s.g 0 + 0x4292f8) 32) ((s.g 14).setWidth 32)))
  guard := fun s _ => Readable s (s.g 0 + 0x4292f8) 4
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 0 (.d32 0x4292f8)).addr (stage r k) 0x2044b6 = s.g 0 + 0x4292f8 := by
      change reg (stage r k) 0 + 0x4292f8 = _
      exact (by rw [u.regs])
    have rd := (u.backed g).busData
    rw [←addr] at rd
    obtain ⟨t,edge,e⟩ := plain h 0x2044b6
      (cmp_m32_r32_rex_effect_step_data 0x2044af 0x44 (by decide) 6 (.base 0 (.d32 0x4292f8)) (by decide) (by decide) (by decide))
      (cmp_m32_r32_rex_effect_exact_data 0x2044af 0x44 (by decide) 6 (.base 0 (.d32 0x4292f8)) (by decide) (by decide) (by decide))
      ⟨h.pc,rd.limit,rd⟩ b2044af rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    have f : flags t = cmpSpec (memLoad (stage r k).external ((AddrMode.base 0 (.d32 0x4292f8)).addr (stage r k) 0x2044b6) 32) ((reg (stage r k) 14).setWidth 32) := exactFlags e.flags
    refine signal (u.keep z) ?_
    rw [cc,(Fetched.result edge o).next o]
    change condHolds 4 (flags t) = _
    rw [f]
    exact (by rw [Backed.load (n := 32) rd,stage_ram,addr,u.load 32 g,u.regs])

def i2044b6 : Site where
  pc := 0x2044b6
  step := fun s => s.go (if (!s.bit) then 0x204490 else 0x2044b8)
  guard := fun s _ => s.test = 4
  sound := by
    intro r k root P s o h map u g
    exact u.keep (cond8 o h 5 0xd8 (!s.bit) (u.ne g) b2044b6 (by decide))

def i2044b8 : Site where
  pc := 0x2044b8
  step := fun s => (s.go 0x2044bb).signal 6 (condHolds 6 (cmpSpec (s.g 2) (s.g 12)))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x2044bb
      (cmp_r64_r64_effect_step 0x2044b8 0x4c 0xe2 (by decide) (by decide))
      (cmp_r64_r64_effect_exact 0x2044b8 0x4c 0xe2 (by decide) (by decide))
      h.pc b2044b8 rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    have f : flags t = cmpSpec (reg (stage r k) 2) (reg (stage r k) 12) := exactFlags e.flags
    refine signal (u.keep z) ?_
    rw [cc,(Fetched.result edge o).next o]
    change condHolds 6 (flags t) = _
    rw [f]
    exact (by rw [u.regs,u.regs])

def i2044bb : Site where
  pc := 0x2044bb
  step := fun s => s.go (if s.bit then 0x204490 else 0x2044bd)
  guard := fun s _ => s.test = 6
  sound := by
    intro r k root P s o h map u g
    exact u.keep (cond8 o h 6 0xd3 s.bit (u.cond g (by decide)) b2044bb (by decide))

def i2044bd : Site where
  pc := 0x2044bd
  step := fun s => (s.go 0x2044c1).signal 4 (condHolds 4 (cmpSpec ((s.g 15).setWidth 32) (0xffffffff#32)))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x2044c1
      (cmp_r32_imm8_rex_effect_step 0x2044bd 0x41 0xff 0xff (by decide) (by decide) (by decide))
      (cmp_r32_imm8_rex_effect_exact 0x2044bd 0x41 0xff 0xff (by decide) (by decide) (by decide))
      h.pc b2044bd rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    have f : flags t = cmpSpec ((reg (stage r k) 15).setWidth 32) (0xffffffff#32) := exactFlags e.flags
    refine signal (u.keep z) ?_
    rw [cc,(Fetched.result edge o).next o]
    change condHolds 4 (flags t) = _
    rw [f]
    exact (by rw [u.regs])

def i2044c1 : Site where
  pc := 0x2044c1
  step := fun s => s.go (if s.bit then 0x20447f else 0x2044c3)
  guard := fun s _ => s.test = 4
  sound := by
    intro r k root P s o h map u g
    exact u.keep (cond8 o h 4 0xbc s.bit (u.cond g (by decide)) b2044c1 (by decide))

def i2044c3 : Site where
  pc := 0x2044c3
  step := fun s => s.set 0x2044c6 6 ((((s.g 15).setWidth 32)).setWidth 64)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x2044c6
      (mov_r32_r32_rex_effect_step 0x2044c3 0x44 0xfe (by decide) (by decide))
      (mov_r32_r32_rex_effect_exact 0x2044c3 0x44 0xfe (by decide) (by decide))
      h.pc b2044c3 rfl rfl
    have z : Changed r k root 0x2044c6 6 ((((reg (stage r k) 15).setWidth 32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i2044c6 : Site where
  pc := 0x2044c6
  step := fun s => s.set 0x2044cd 6 (BitVec.ofInt 64 ((s.g 6).toInt * (0x2068#64).toInt))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x2044cd
      (imul_r64_r64_imm32_effect_step 0x2044c6 0x48 (by decide) 0xf6 (by decide) 0x2068)
      (imul_r64_r64_imm32_effect_exact 0x2044c6 0x48 (by decide) 0xf6 (by decide) 0x2068)
      h.pc b2044c6 rfl rfl
    have z : Changed r k root 0x2044cd 6 (BitVec.ofInt 64 ((reg (stage r k) 6).toInt * (0x2068#64).toInt)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 6,.flags,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i2044cd : Site where
  pc := 0x2044cd
  step := fun s => (s.go 0x2044d4).signal 2 (condHolds 2 (cmpSpec (s.g 2) (memLoad s.ram (s.g 6 + 0x222ae0) 64)))
  guard := fun s _ => Readable s (s.g 6 + 0x222ae0) 8
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 6 (.d32 0x222ae0)).addr (stage r k) 0x2044d4 = s.g 6 + 0x222ae0 := by
      change reg (stage r k) 6 + 0x222ae0 = _
      exact (by rw [u.regs])
    have rd := (u.backed g).busData
    rw [←addr] at rd
    obtain ⟨t,edge,e⟩ := plain h 0x2044d4
      (cmp_r64_m64_effect_step_data 0x2044cd 0x48 (by decide) 2 (.base 6 (.d32 0x222ae0)) (by decide) (by decide) (by decide))
      (cmp_r64_m64_effect_exact_data 0x2044cd 0x48 (by decide) 2 (.base 6 (.d32 0x222ae0)) (by decide) (by decide) (by decide))
      ⟨h.pc,rd.limit,rd⟩ b2044cd rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    have f : flags t = cmpSpec (reg (stage r k) 2) (memLoad (stage r k).external ((AddrMode.base 6 (.d32 0x222ae0)).addr (stage r k) 0x2044d4) 64) := exactFlags e.flags
    refine signal (u.keep z) ?_
    rw [cc,(Fetched.result edge o).next o]
    change condHolds 2 (flags t) = _
    rw [f]
    exact (by rw [Backed.load (n := 64) rd,stage_ram,addr,u.load 64 g,u.regs])

def i2044d4 : Site where
  pc := 0x2044d4
  step := fun s => s.go (if s.bit then 0x20447f else 0x2044d6)
  guard := fun s _ => s.test = 2
  sound := by
    intro r k root P s o h map u g
    exact u.keep (cond8 o h 2 0xa9 s.bit (u.cond g (by decide)) b2044d4 (by decide))

def i2044d6 : Site where
  pc := 0x2044d6
  step := fun s => s.go 0x204490
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    exact u.keep (jump8 o h 0xb8 b2044d6 (by decide))

def i2044e0 : Site where
  pc := 0x2044e0
  step := fun s => (s.go 0x2044e4).signal 4 (condHolds 4 (cmpSpec ((s.g 15).setWidth 32) (0xffffffff#32)))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x2044e4
      (cmp_r32_imm8_rex_effect_step 0x2044e0 0x41 0xff 0xff (by decide) (by decide) (by decide))
      (cmp_r32_imm8_rex_effect_exact 0x2044e0 0x41 0xff 0xff (by decide) (by decide) (by decide))
      h.pc b2044e0 rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    have f : flags t = cmpSpec ((reg (stage r k) 15).setWidth 32) (0xffffffff#32) := exactFlags e.flags
    refine signal (u.keep z) ?_
    rw [cc,(Fetched.result edge o).next o]
    change condHolds 4 (flags t) = _
    rw [f]
    exact (by rw [u.regs])

def i2044e4 : Site where
  pc := 0x2044e4
  step := fun s => s.go (if s.bit then 0x204457 else 0x2044ea)
  guard := fun s _ => s.test = 4
  sound := by
    intro r k root P s o h map u g
    exact u.keep (cond32 o h 4 0xffffff6d s.bit (u.cond g (by decide)) b2044e4 (by decide))

def i2044ea : Site where
  pc := 0x2044ea
  step := fun s => s.write 0x2044ee (s.g 5 + 0xffffffffffffffb0) (s.g 7)
  guard := fun s P => WritableBytes s (s.g 5 + 0xffffffffffffffb0) 8 P
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 5 (.d8 0xb0)).addr (stage r k) 0x2044ee = s.g 5 + 0xffffffffffffffb0 := by
      change reg (stage r k) 5 + 0xffffffffffffffb0 = _
      exact (by rw [u.regs])
    have wr := u.writeOk g
    rw [←stage_ram,←addr] at wr
    obtain ⟨t,st⟩ := store h 0x2044ee (reg (stage r k) 7) wr
      (mov_m64_r64_effect_step_data 0x2044ea 0x48 (by decide) 7 (.base 5 (.d8 0xb0)) (by decide) (by decide) (by decide))
      (mov_m64_r64_effect_exact_data 0x2044ea 0x48 (by decide) 7 (.base 5 (.d8 0xb0)) (by decide) (by decide) (by decide))
      ⟨h.pc,wr.valid root⟩ b2044ea (by exact Lift.applyWrites_mem_external _ _ _) rfl
      (by intro j; simp [movM64R64Effect])
    rw [addr] at st
    exact u.store g o h.covered st (by rw [u.regs])

def i2044ee : Site where
  pc := 0x2044ee
  step := fun s => s.set 0x2044f6 13 (((s.g 7 <<< 3) + 0x0))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x2044f6
      (lea_r64_effect_step 0x2044ee 0x4c (by decide) 5 (.abs (some 7) 3 0x0) (by decide) (by decide) (by decide))
      (lea_r64_effect_exact 0x2044ee 0x4c (by decide) 5 (.abs (some 7) 3 0x0) (by decide) (by decide) (by decide))
      h.pc b2044ee rfl rfl
    have z : Changed r k root 0x2044f6 13 (((reg (stage r k) 7 <<< 3) + 0x0)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 13,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i2044f6 : Site where
  pc := 0x2044f6
  step := fun s => s.set 0x2044fe 3 (((s.g 13 <<< 3) + 0x0))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x2044fe
      (lea_r64_effect_step 0x2044f6 0x4a (by decide) 3 (.abs (some 13) 3 0x0) (by decide) (by decide) (by decide))
      (lea_r64_effect_exact 0x2044f6 0x4a (by decide) 3 (.abs (some 13) 3 0x0) (by decide) (by decide) (by decide))
      h.pc b2044f6 rfl rfl
    have z : Changed r k root 0x2044fe 3 (((reg (stage r k) 13 <<< 3) + 0x0)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 3,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i2044fe : Site where
  pc := 0x2044fe
  step := fun s => s.set 0x204501 3 ((s.g 3) + (s.g 13))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204501
      (add_r64_r64_effect_step 0x2044fe 0x4c 0xeb (by decide) (by decide))
      (add_r64_r64_effect_exact 0x2044fe 0x4c 0xeb (by decide) (by decide))
      h.pc b2044fe rfl rfl
    have z : Changed r k root 0x204501 3 ((reg (stage r k) 3) + (reg (stage r k) 13)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 3,.flags,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs,u.regs])

def i204501 : Site where
  pc := 0x204501
  step := fun s => s.set 0x204509 7 (((s.g 13 <<< 3) + 0x629980))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204509
      (lea_r64_effect_step 0x204501 0x4a (by decide) 7 (.abs (some 13) 3 0x629980) (by decide) (by decide) (by decide))
      (lea_r64_effect_exact 0x204501 0x4a (by decide) 7 (.abs (some 13) 3 0x629980) (by decide) (by decide) (by decide))
      h.pc b204501 rfl rfl
    have z : Changed r k root 0x204509 7 (((reg (stage r k) 13 <<< 3) + 0x629980)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i204509 : Site where
  pc := 0x204509
  step := fun s => s.set 0x20450c 7 ((s.g 7) + (s.g 13))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x20450c
      (add_r64_r64_effect_step 0x204509 0x4c 0xef (by decide) (by decide))
      (add_r64_r64_effect_exact 0x204509 0x4c 0xef (by decide) (by decide))
      h.pc b204509 rfl rfl
    have z : Changed r k root 0x20450c 7 ((reg (stage r k) 7) + (reg (stage r k) 13)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 7,.flags,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs,u.regs])

def i20450c : Site where
  pc := 0x20450c
  step := fun s => s.set 0x204511 2 (((0x48#32)).setWidth 64)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204511
      (mov_r32_imm32_effect_step 0x20450c 0xba (by unfold MovImmOpcode; decide) 0x48)
      (mov_r32_imm32_effect_exact 0x20450c 0xba (by unfold MovImmOpcode; decide) 0x48)
      h.pc b20450c rfl rfl
    have z : Changed r k root 0x204511 2 (((0x48#32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl)
    exact u.change z (rfl)

def i204511 : Site where
  pc := 0x204511
  step := fun s => s.set 0x204513 6 ((((s.g 6).setWidth 32) ^^^ ((s.g 6).setWidth 32)).setWidth 64)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204513
      (xor_r32_r32_effect_step 0x204511 0xf6 (by decide))
      (xor_r32_r32_effect_exact 0x204511 0xf6 (by decide))
      h.pc b204511 rfl rfl
    have z : Changed r k root 0x204513 6 ((((reg (stage r k) 6).setWidth 32) ^^^ ((reg (stage r k) 6).setWidth 32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 6,.flags,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i204513 : Site where
  pc := 0x204513
  step := fun s => s.push 0x206ef0 0x204518
  guard := fun s P => StackSlot s P
  sound := by
    intro r k root P s o h map u g
    exact u.push g (call o h (by rw [u.regs]) (u.cell g.cell) 0x29d8 b204513 (by decide)) rfl

def i204518 : Site where
  pc := 0x204518
  step := fun s => s.set 0x20451b 0 ((((s.g 15).setWidth 32)).setWidth 64)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x20451b
      (mov_r32_r32_rex_effect_step 0x204518 0x44 0xf8 (by decide) (by decide))
      (mov_r32_r32_rex_effect_exact 0x204518 0x44 0xf8 (by decide) (by decide))
      h.pc b204518 rfl rfl
    have z : Changed r k root 0x20451b 0 ((((reg (stage r k) 15).setWidth 32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i20451b : Site where
  pc := 0x20451b
  step := fun s => s.set 0x204522 0 (BitVec.ofInt 64 ((s.g 0).toInt * (0x2068#64).toInt))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204522
      (imul_r64_r64_imm32_effect_step 0x20451b 0x48 (by decide) 0xc0 (by decide) 0x2068)
      (imul_r64_r64_imm32_effect_exact 0x20451b 0x48 (by decide) 0xc0 (by decide) 0x2068)
      h.pc b20451b rfl rfl
    have z : Changed r k root 0x204522 0 (BitVec.ofInt 64 ((reg (stage r k) 0).toInt * (0x2068#64).toInt)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i204522 : Site where
  pc := 0x204522
  step := fun s => s.set 0x204529 12 ((memLoad s.ram (s.g 0 + 0x222ae0) 64))
  guard := fun s _ => Readable s (s.g 0 + 0x222ae0) 8
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 0 (.d32 0x222ae0)).addr (stage r k) 0x204529 = s.g 0 + 0x222ae0 := by
      change reg (stage r k) 0 + 0x222ae0 = _
      exact (by rw [u.regs])
    have rd := (u.backed g).busData
    rw [←addr] at rd
    obtain ⟨t,edge,e⟩ := plain h 0x204529
      (mov_r64_m64_effect_step_data 0x204522 0x4c (by decide) 4 (.base 0 (.d32 0x222ae0)) (by decide) (by decide) (by decide))
      (mov_r64_m64_effect_exact_data 0x204522 0x4c (by decide) 4 (.base 0 (.d32 0x222ae0)) (by decide) (by decide) (by decide))
      ⟨h.pc,rd.limit,rd⟩ b204522 rfl rfl
    have z : Changed r k root 0x204529 12 ((memLoad (stage r k).external ((AddrMode.base 0 (.d32 0x222ae0)).addr (stage r k) 0x204529) 64)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 12,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [Backed.load (n := 64) rd,stage_ram,addr,u.load 64 g])

def i204529 : Site where
  pc := 0x204529
  step := fun s => s.write 0x204531 (s.g 13 + (s.g 13 <<< 3) + 0x629980) (s.g 12)
  guard := fun s P => WritableBytes s (s.g 13 + (s.g 13 <<< 3) + 0x629980) 8 P
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.sib 13 (some 13) 3 (.d32 0x629980)).addr (stage r k) 0x204531 = s.g 13 + (s.g 13 <<< 3) + 0x629980 := by
      change reg (stage r k) 13 + (reg (stage r k) 13 <<< 3) + 0x629980 = _
      exact (by rw [u.regs])
    have wr := u.writeOk g
    rw [←stage_ram,←addr] at wr
    obtain ⟨t,st⟩ := store h 0x204531 (reg (stage r k) 12) wr
      (mov_m64_r64_effect_step_data 0x204529 0x4f (by decide) 4 (.sib 13 (some 13) 3 (.d32 0x629980)) (by decide) (by decide) (by decide))
      (mov_m64_r64_effect_exact_data 0x204529 0x4f (by decide) 4 (.sib 13 (some 13) 3 (.d32 0x629980)) (by decide) (by decide) (by decide))
      ⟨h.pc,wr.valid root⟩ b204529 (by exact Lift.applyWrites_mem_external _ _ _) rfl
      (by intro j; simp [movM64R64Effect])
    rw [addr] at st
    exact u.store g o h.covered st (by rw [u.regs])

def i204531 : Site where
  pc := 0x204531
  step := fun s => s.write 0x20453c (s.g 13 + (s.g 13 <<< 3) + 0x629988) (0x48#16)
  guard := fun s P => WritableBytes s (s.g 13 + (s.g 13 <<< 3) + 0x629988) 2 P
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.sib 13 (some 13) 3 (.d32 0x629988)).addr (stage r k) 0x20453c = s.g 13 + (s.g 13 <<< 3) + 0x629988 := by
      change reg (stage r k) 13 + (reg (stage r k) 13 <<< 3) + 0x629988 = _
      exact (by rw [u.regs])
    have wr := u.writeOk g
    rw [←stage_ram,←addr] at wr
    obtain ⟨t,st⟩ := store h 0x20453c (0x48#16) wr
      (mov_m16_imm16_rex_effect_step_data 0x204531 0x43 (by decide) (.sib 13 (some 13) 3 (.d32 0x629988)) (by decide) (by decide) (by decide) 0x48)
      (mov_m16_imm16_rex_effect_exact_data 0x204531 0x43 (by decide) (.sib 13 (some 13) 3 (.d32 0x629988)) (by decide) (by decide) (by decide) 0x48)
      ⟨h.pc,wr.valid root⟩ b204531 (by exact Lift.applyWrites_mem_external _ _ _) rfl
      (by intro j; simp [movM16Imm16RexEffect])
    rw [addr] at st
    exact u.store g o h.covered st (rfl)

def i20453c : Site where
  pc := 0x20453c
  step := fun s => s.set 0x204542 1 (((memLoad s.ram (s.g 0 + 0x222af0) 32)).setWidth 64)
  guard := fun s _ => Readable s (s.g 0 + 0x222af0) 4
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 0 (.d32 0x222af0)).addr (stage r k) 0x204542 = s.g 0 + 0x222af0 := by
      change reg (stage r k) 0 + 0x222af0 = _
      exact (by rw [u.regs])
    have rd := (u.backed g).busData
    rw [←addr] at rd
    obtain ⟨t,edge,e⟩ := plain h 0x204542
      (mov_r32_m32_low_effect_step_data 0x20453c 1 (.base 0 (.d32 0x222af0)) (by decide) (by decide) (by decide))
      (mov_r32_m32_low_effect_exact_data 0x20453c 1 (.base 0 (.d32 0x222af0)) (by decide) (by decide) (by decide))
      ⟨h.pc,rd.limit,rd⟩ b20453c rfl rfl
    have z : Changed r k root 0x204542 1 (((memLoad (stage r k).external ((AddrMode.base 0 (.d32 0x222af0)).addr (stage r k) 0x204542) 32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [Backed.load (n := 32) rd,stage_ram,addr,u.load 32 g])

def i204542 : Site where
  pc := 0x204542
  step := fun s => s.set 0x204547 2 (((0xf000#32)).setWidth 64)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204547
      (mov_r32_imm32_effect_step 0x204542 0xba (by unfold MovImmOpcode; decide) 0xf000)
      (mov_r32_imm32_effect_exact 0x204542 0xba (by unfold MovImmOpcode; decide) 0xf000)
      h.pc b204542 rfl rfl
    have z : Changed r k root 0x204547 2 (((0xf000#32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl)
    exact u.change z (rfl)

def i204547 : Site where
  pc := 0x204547
  step := fun s => s.set 0x204549 1 ((((s.g 1).setWidth 32) &&& ((s.g 2).setWidth 32)).setWidth 64)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204549
      (and_r32_r32_effect_step 0x204547 0xd1 (by decide))
      (and_r32_r32_effect_exact 0x204547 0xd1 (by decide))
      h.pc b204547 rfl rfl
    have z : Changed r k root 0x204549 1 ((((reg (stage r k) 1).setWidth 32) &&& ((reg (stage r k) 2).setWidth 32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 1,.flags,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs,u.regs])

def i204549 : Site where
  pc := 0x204549
  step := fun s => (s.go 0x20454f).signal 4 (condHolds 4 (cmpSpec ((s.g 1).setWidth 32) (0x4000#32)))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x20454f
      (cmp_r32_imm32_effect_step 0x204549 0xf9 0x4000 (by decide) (by decide))
      (cmp_r32_imm32_effect_exact 0x204549 0xf9 0x4000 (by decide) (by decide))
      h.pc b204549 rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    have f : flags t = cmpSpec ((reg (stage r k) 1).setWidth 32) (0x4000#32) := exactFlags e.flags
    refine signal (u.keep z) ?_
    rw [cc,(Fetched.result edge o).next o]
    change condHolds 4 (flags t) = _
    rw [f]
    exact (by rw [u.regs])

def i20454f : Site where
  pc := 0x20454f
  step := fun s => s.set 0x204552 1 (mergeGPR 8 (if (!s.bit) then 1#8 else 0#8) (s.g 1))
  guard := fun s _ => s.test = 4
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204552
      (setcc_r8_effect_step 0x20454f 5 0xc1 (by decide) (by decide) (!s.bit))
      (setcc_r8_effect_exact 0x20454f 5 0xc1 (by decide) (by decide) (!s.bit))
      ⟨h.pc,(u.ne g)⟩ b20454f rfl rfl
    have z : Changed r k root 0x204552 1 (mergeGPR 8 (if (!s.bit) then 1#8 else 0#8) (reg (stage r k) 1)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i204552 : Site where
  pc := 0x204552
  step := fun s => s.set 0x204555 1 (mergeGPR 8 (((s.g 1).setWidth 8) <<< 2) (s.g 1))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204555
      (shl_r8_imm8_effect_step 0x204552 0xe1 0x2 (by decide) (by decide) (by decide))
      (shl_r8_imm8_effect_exact 0x204552 0xe1 0x2 (by decide) (by decide) (by decide))
      h.pc b204552 rfl rfl
    have z : Changed r k root 0x204555 1 (mergeGPR 8 (((reg (stage r k) 1).setWidth 8) <<< 2) (reg (stage r k) 1)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 1,.flags,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i204555 : Site where
  pc := 0x204555
  step := fun s => s.set 0x204558 1 (mergeGPR 8 (((s.g 1).setWidth 8) + (0x4#8)) (s.g 1))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204558
      (add_r8_imm8_effect_step 0x204555 0xc1 0x4 (by decide) (by decide) (by decide))
      (add_r8_imm8_effect_exact 0x204555 0xc1 0x4 (by decide) (by decide) (by decide))
      h.pc b204555 rfl rfl
    have z : Changed r k root 0x204558 1 (mergeGPR 8 (((reg (stage r k) 1).setWidth 8) + (0x4#8)) (reg (stage r k) 1)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 1,.flags,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i204558 : Site where
  pc := 0x204558
  step := fun s => s.write 0x204560 (s.g 13 + (s.g 13 <<< 3) + 0x62998a) ((s.g 1).setWidth 8)
  guard := fun s P => WritableBytes s (s.g 13 + (s.g 13 <<< 3) + 0x62998a) 1 P
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.sib 13 (some 13) 3 (.d32 0x62998a)).addr (stage r k) 0x204560 = s.g 13 + (s.g 13 <<< 3) + 0x62998a := by
      change reg (stage r k) 13 + (reg (stage r k) 13 <<< 3) + 0x62998a = _
      exact (by rw [u.regs])
    have wr := u.writeOk g
    rw [←stage_ram,←addr] at wr
    obtain ⟨t,st⟩ := store h 0x204560 ((reg (stage r k) 1).setWidth 8) wr
      (mov_m8_r8_rex_effect_step_data 0x204558 0x43 (by decide) 1 (.sib 13 (some 13) 3 (.d32 0x62998a)) (by decide) (by decide) (by decide))
      (mov_m8_r8_rex_effect_exact_data 0x204558 0x43 (by decide) 1 (.sib 13 (some 13) 3 (.d32 0x62998a)) (by decide) (by decide) (by decide))
      ⟨h.pc,wr.valid root⟩ b204558 (by exact Lift.applyWrites_mem_external _ _ _) rfl
      (by intro j; simp [movM8R8Effect])
    rw [addr] at st
    exact u.store g o h.covered st (by rw [u.regs])

def i204560 : Site where
  pc := 0x204560
  step := fun s => s.set 0x204562 1 ((((s.g 1).setWidth 32) ^^^ ((s.g 1).setWidth 32)).setWidth 64)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204562
      (xor_r32_r32_effect_step 0x204560 0xc9 (by decide))
      (xor_r32_r32_effect_exact 0x204560 0xc9 (by decide))
      h.pc b204560 rfl rfl
    have z : Changed r k root 0x204562 1 ((((reg (stage r k) 1).setWidth 32) ^^^ ((reg (stage r k) 1).setWidth 32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 1,.flags,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i204562 : Site where
  pc := 0x204562
  step := fun s => s.go 0x204570
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204570
      (nop_m_effect_step 0x204562 [0x66,0x66,0x66,0x66,0x66,0x2e] (by simp [NopPrefix] <;> decide) (by decide) (.sib 0 (some 0) 0 (.d32 0x0)) (by decide) (by decide) (by decide))
      (nop_m_effect_exact 0x204562 [0x66,0x66,0x66,0x66,0x66,0x2e] (by simp [NopPrefix] <;> decide) (by decide) (.sib 0 (some 0) 0 (.d32 0x0)) (by decide) (by decide) (by decide))
      h.pc b204562 rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    exact u.keep z

def i204570 : Site where
  pc := 0x204570
  step := fun s => s.set 0x204578 2 (((memLoad s.ram (s.g 0 + (s.g 1 <<< 0) + 0x222b08) 8).setWidth 32).setWidth 64)
  guard := fun s _ => Readable s (s.g 0 + (s.g 1 <<< 0) + 0x222b08) 1
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.sib 0 (some 1) 0 (.d32 0x222b08)).addr (stage r k) 0x204578 = s.g 0 + (s.g 1 <<< 0) + 0x222b08 := by
      change reg (stage r k) 0 + (reg (stage r k) 1 <<< 0) + 0x222b08 = _
      exact (by rw [u.regs,u.regs])
    have rd := (u.backed g).busData
    rw [←addr] at rd
    obtain ⟨t,edge,e⟩ := plain h 0x204578
      (movzx_r32_m8_effect_step_data 0x204570 2 (.sib 0 (some 1) 0 (.d32 0x222b08)) (by decide) (by decide) (by decide))
      (movzx_r32_m8_effect_exact_data 0x204570 2 (.sib 0 (some 1) 0 (.d32 0x222b08)) (by decide) (by decide) (by decide))
      ⟨h.pc,rd.limit,rd⟩ b204570 rfl rfl
    have z : Changed r k root 0x204578 2 (((memLoad (stage r k).external ((AddrMode.sib 0 (some 1) 0 (.d32 0x222b08)).addr (stage r k) 0x204578) 8).setWidth 32).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [Backed.load (n := 8) rd,stage_ram,addr,u.load 8 g])

def i204578 : Site where
  pc := 0x204578
  step := fun s => (s.go 0x20457a).signal 4 (((((s.g 2).setWidth 8) &&& ((s.g 2).setWidth 8)) == 0))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x20457a
      (test_r8_r8_effect_step 0x204578 0xd2 (by decide) (by decide) (by decide))
      (test_r8_r8_effect_exact 0x204578 0xd2 (by decide) (by decide) (by decide))
      h.pc b204578 rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    have f : (flags t).ZF = ((((reg (stage r k) 2).setWidth 8) &&& ((reg (stage r k) 2).setWidth 8)) == 0) := e.flags.2.2.2.1
    refine signal (u.keep z) ?_
    rw [cc,(Fetched.result edge o).next o]
    change (flags t).ZF = _
    rw [f]
    exact (by rw [u.regs])

def i20457a : Site where
  pc := 0x20457a
  step := fun s => s.go (if s.bit then 0x204450 else 0x204580)
  guard := fun s _ => s.test = 4
  sound := by
    intro r k root P s o h map u g
    exact u.keep (cond32 o h 4 0xfffffed0 s.bit (u.cond g (by decide)) b20457a (by decide))

def i204580 : Site where
  pc := 0x204580
  step := fun s => s.write 0x204587 (s.g 3 + (s.g 1 <<< 0) + 0x62998b) ((s.g 2).setWidth 8)
  guard := fun s P => WritableBytes s (s.g 3 + (s.g 1 <<< 0) + 0x62998b) 1 P
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.sib 3 (some 1) 0 (.d32 0x62998b)).addr (stage r k) 0x204587 = s.g 3 + (s.g 1 <<< 0) + 0x62998b := by
      change reg (stage r k) 3 + (reg (stage r k) 1 <<< 0) + 0x62998b = _
      exact (by rw [u.regs,u.regs])
    have wr := u.writeOk g
    rw [←stage_ram,←addr] at wr
    obtain ⟨t,st⟩ := store h 0x204587 ((reg (stage r k) 2).setWidth 8) wr
      (mov_m8_r8_effect_step_data 0x204580 2 (by decide) (.sib 3 (some 1) 0 (.d32 0x62998b)) (by decide) (by decide) (by decide))
      (mov_m8_r8_effect_exact_data 0x204580 2 (by decide) (.sib 3 (some 1) 0 (.d32 0x62998b)) (by decide) (by decide) (by decide))
      ⟨h.pc,wr.valid root⟩ b204580 (by exact Lift.applyWrites_mem_external _ _ _) rfl
      (by intro j; simp [movM8R8Effect])
    rw [addr] at st
    exact u.store g o h.covered st (by rw [u.regs])

def i204587 : Site where
  pc := 0x204587
  step := fun s => s.set 0x20458a 1 ((s.g 1) + 1)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x20458a
      (inc_r64_effect_step 0x204587 0x48 0xc1 (by decide) (by decide) (by decide))
      (inc_r64_effect_exact 0x204587 0x48 0xc1 (by decide) (by decide) (by decide))
      h.pc b204587 rfl rfl
    have z : Changed r k root 0x20458a 1 ((reg (stage r k) 1) + 1) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 1,.flags,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i20458a : Site where
  pc := 0x20458a
  step := fun s => (s.go 0x20458e).signal 4 (condHolds 4 (cmpSpec (s.g 1) (0x3c#64)))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x20458e
      (cmp_r64_imm8_effect_step 0x20458a 0x48 0xf9 0x3c (by decide) (by decide) (by decide))
      (cmp_r64_imm8_effect_exact 0x20458a 0x48 0xf9 0x3c (by decide) (by decide) (by decide))
      h.pc b20458a rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    have f : flags t = cmpSpec (reg (stage r k) 1) (0x3c#64) := exactFlags e.flags
    refine signal (u.keep z) ?_
    rw [cc,(Fetched.result edge o).next o]
    change condHolds 4 (flags t) = _
    rw [f]
    exact (by rw [u.regs])

def i20458e : Site where
  pc := 0x20458e
  step := fun s => s.go (if (!s.bit) then 0x204570 else 0x204590)
  guard := fun s _ => s.test = 4
  sound := by
    intro r k root P s o h map u g
    exact u.keep (cond8 o h 5 0xe0 (!s.bit) (u.ne g) b20458e (by decide))

def i204590 : Site where
  pc := 0x204590
  step := fun s => s.go 0x204450
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    exact u.keep (jump32 o h 0xfffffebb b204590 (by decide))

def i20459d : Site where
  pc := 0x20459d
  step := fun s => s.set 0x2045a1 7 ((s.g 7) <<< 3)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x2045a1
      (shl_r64_imm8_effect_step 0x20459d 0x48 0xe7 0x3 (by decide) (by decide) (by decide))
      (shl_r64_imm8_effect_exact 0x20459d 0x48 0xe7 0x3 (by decide) (by decide) (by decide))
      h.pc b20459d rfl rfl
    have z : Changed r k root 0x2045a1 7 ((reg (stage r k) 7) <<< 3) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 7,.flags,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i2045a1 : Site where
  pc := 0x2045a1
  step := fun s => s.set 0x2045a5 15 ((s.g 7 + (s.g 7 <<< 3) + 0x0))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x2045a5
      (lea_r64_effect_step 0x2045a1 0x4c (by decide) 7 (.sib 7 (some 7) 3 .none) (by decide) (by decide) (by decide))
      (lea_r64_effect_exact 0x2045a1 0x4c (by decide) 7 (.sib 7 (some 7) 3 .none) (by decide) (by decide) (by decide))
      h.pc b2045a1 rfl rfl
    have z : Changed r k root 0x2045a5 15 ((reg (stage r k) 7 + (reg (stage r k) 7 <<< 3) + 0x0)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 15,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i2045a5 : Site where
  pc := 0x2045a5
  step := fun s => s.set 0x2045aa 2 (((0x629980#32)).setWidth 64)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x2045aa
      (mov_r32_imm32_effect_step 0x2045a5 0xba (by unfold MovImmOpcode; decide) 0x629980)
      (mov_r32_imm32_effect_exact 0x2045a5 0xba (by unfold MovImmOpcode; decide) 0x629980)
      h.pc b2045a5 rfl rfl
    have z : Changed r k root 0x2045aa 2 (((0x629980#32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl)
    exact u.change z (rfl)

def i2045aa : Site where
  pc := 0x2045aa
  step := fun s => s.set 0x2045ae 7 ((memLoad s.ram (s.g 5 + 0xffffffffffffffc8) 64))
  guard := fun s _ => Readable s (s.g 5 + 0xffffffffffffffc8) 8
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 5 (.d8 0xc8)).addr (stage r k) 0x2045ae = s.g 5 + 0xffffffffffffffc8 := by
      change reg (stage r k) 5 + 0xffffffffffffffc8 = _
      exact (by rw [u.regs])
    have rd := (u.backed g).busData
    rw [←addr] at rd
    obtain ⟨t,edge,e⟩ := plain h 0x2045ae
      (mov_r64_m64_effect_step_data 0x2045aa 0x48 (by decide) 7 (.base 5 (.d8 0xc8)) (by decide) (by decide) (by decide))
      (mov_r64_m64_effect_exact_data 0x2045aa 0x48 (by decide) 7 (.base 5 (.d8 0xc8)) (by decide) (by decide) (by decide))
      ⟨h.pc,rd.limit,rd⟩ b2045aa rfl rfl
    have z : Changed r k root 0x2045ae 7 ((memLoad (stage r k).external ((AddrMode.base 5 (.d8 0xc8)).addr (stage r k) 0x2045ae) 64)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [Backed.load (n := 64) rd,stage_ram,addr,u.load 64 g])

def i2045ae : Site where
  pc := 0x2045ae
  step := fun s => s.set 0x2045b2 6 ((memLoad s.ram (s.g 5 + 0xffffffffffffffc0) 64))
  guard := fun s _ => Readable s (s.g 5 + 0xffffffffffffffc0) 8
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 5 (.d8 0xc0)).addr (stage r k) 0x2045b2 = s.g 5 + 0xffffffffffffffc0 := by
      change reg (stage r k) 5 + 0xffffffffffffffc0 = _
      exact (by rw [u.regs])
    have rd := (u.backed g).busData
    rw [←addr] at rd
    obtain ⟨t,edge,e⟩ := plain h 0x2045b2
      (mov_r64_m64_effect_step_data 0x2045ae 0x48 (by decide) 6 (.base 5 (.d8 0xc0)) (by decide) (by decide) (by decide))
      (mov_r64_m64_effect_exact_data 0x2045ae 0x48 (by decide) 6 (.base 5 (.d8 0xc0)) (by decide) (by decide) (by decide))
      ⟨h.pc,rd.limit,rd⟩ b2045ae rfl rfl
    have z : Changed r k root 0x2045b2 6 ((memLoad (stage r k).external ((AddrMode.base 5 (.d8 0xc0)).addr (stage r k) 0x2045b2) 64)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [Backed.load (n := 64) rd,stage_ram,addr,u.load 64 g])

def i2045b2 : Site where
  pc := 0x2045b2
  step := fun s => s.set 0x2045b5 1 ((s.g 15))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x2045b5
      (mov_r64_r64_effect_step 0x2045b2 0x4c 0xf9 (by decide) (by decide))
      (mov_r64_r64_effect_exact 0x2045b2 0x4c 0xf9 (by decide) (by decide))
      h.pc b2045b2 rfl rfl
    have z : Changed r k root 0x2045b5 1 ((reg (stage r k) 15)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i2045ba : Site where
  pc := 0x2045ba
  step := fun s => s.set 0x2045bd 1 ((s.g 0))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x2045bd
      (mov_r64_r64_effect_step 0x2045ba 0x48 0xc1 (by decide) (by decide))
      (mov_r64_r64_effect_exact 0x2045ba 0x48 0xc1 (by decide) (by decide))
      h.pc b2045ba rfl rfl
    have z : Changed r k root 0x2045bd 1 ((reg (stage r k) 0)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i2045bd : Site where
  pc := 0x2045bd
  step := fun s => s.set 0x2045c4 0 ((0xfffffffffffffff2#64))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x2045c4
      (mov_r64_imm32_effect_step 0x2045bd 0x48 0xc0 (by decide) (by decide) (by decide) 0xfffffff2)
      (mov_r64_imm32_effect_exact 0x2045bd 0x48 0xc0 (by decide) (by decide) (by decide) 0xfffffff2)
      h.pc b2045bd rfl rfl
    have z : Changed r k root 0x2045c4 0 ((0xfffffffffffffff2#64)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl)
    exact u.change z (rfl)

def i2045c4 : Site where
  pc := 0x2045c4
  step := fun s => (s.go 0x2045c7).signal 4 ((((s.g 1) &&& (s.g 1)) == 0))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x2045c7
      (test_r64_r64_effect_step 0x2045c4 0x48 0xc9 (by decide) (by decide))
      (test_r64_r64_effect_exact 0x2045c4 0x48 0xc9 (by decide) (by decide))
      h.pc b2045c4 rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    have f : (flags t).ZF = (((reg (stage r k) 1) &&& (reg (stage r k) 1)) == 0) := e.flags.2.2.2.1
    refine signal (u.keep z) ?_
    rw [cc,(Fetched.result edge o).next o]
    change (flags t).ZF = _
    rw [f]
    exact (by rw [u.regs])

def i2045c7 : Site where
  pc := 0x2045c7
  step := fun s => s.go (if (!s.bit) then 0x2045d4 else 0x2045c9)
  guard := fun s _ => s.test = 4
  sound := by
    intro r k root P s o h map u g
    exact u.keep (cond8 o h 5 0xb (!s.bit) (u.ne g) b2045c7 (by decide))

def i2045c9 : Site where
  pc := 0x2045c9
  step := fun s => s.set 0x2045cd 0 ((memLoad s.ram (s.g 5 + 0xffffffffffffffd0) 64))
  guard := fun s _ => Readable s (s.g 5 + 0xffffffffffffffd0) 8
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 5 (.d8 0xd0)).addr (stage r k) 0x2045cd = s.g 5 + 0xffffffffffffffd0 := by
      change reg (stage r k) 5 + 0xffffffffffffffd0 = _
      exact (by rw [u.regs])
    have rd := (u.backed g).busData
    rw [←addr] at rd
    obtain ⟨t,edge,e⟩ := plain h 0x2045cd
      (mov_r64_m64_effect_step_data 0x2045c9 0x48 (by decide) 0 (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide))
      (mov_r64_m64_effect_exact_data 0x2045c9 0x48 (by decide) 0 (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide))
      ⟨h.pc,rd.limit,rd⟩ b2045c9 rfl rfl
    have z : Changed r k root 0x2045cd 0 ((memLoad (stage r k).external ((AddrMode.base 5 (.d8 0xd0)).addr (stage r k) 0x2045cd) 64)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [Backed.load (n := 64) rd,stage_ram,addr,u.load 64 g])

def i2045cd : Site where
  pc := 0x2045cd
  step := fun s => s.write 0x2045d1 (s.g 0 + 0x10) (s.g 12)
  guard := fun s P => WritableBytes s (s.g 0 + 0x10) 8 P
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 0 (.d8 0x10)).addr (stage r k) 0x2045d1 = s.g 0 + 0x10 := by
      change reg (stage r k) 0 + 0x10 = _
      exact (by rw [u.regs])
    have wr := u.writeOk g
    rw [←stage_ram,←addr] at wr
    obtain ⟨t,st⟩ := store h 0x2045d1 (reg (stage r k) 12) wr
      (mov_m64_r64_effect_step_data 0x2045cd 0x4c (by decide) 4 (.base 0 (.d8 0x10)) (by decide) (by decide) (by decide))
      (mov_m64_r64_effect_exact_data 0x2045cd 0x4c (by decide) 4 (.base 0 (.d8 0x10)) (by decide) (by decide) (by decide))
      ⟨h.pc,wr.valid root⟩ b2045cd (by exact Lift.applyWrites_mem_external _ _ _) rfl
      (by intro j; simp [movM64R64Effect])
    rw [addr] at st
    exact u.store g o h.covered st (by rw [u.regs])

def i2045d1 : Site where
  pc := 0x2045d1
  step := fun s => s.set 0x2045d4 0 ((s.g 15))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x2045d4
      (mov_r64_r64_effect_step 0x2045d1 0x4c 0xf8 (by decide) (by decide))
      (mov_r64_r64_effect_exact 0x2045d1 0x4c 0xf8 (by decide) (by decide))
      h.pc b2045d1 rfl rfl
    have z : Changed r k root 0x2045d4 0 ((reg (stage r k) 15)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i2045d4 : Site where
  pc := 0x2045d4
  step := fun s => s.set 0x2045d8 4 ((s.g 4) + (0x28#64))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x2045d8
      (add_r64_imm8_effect_step 0x2045d4 0x48 0xc4 0x28 (by decide) (by decide) (by decide))
      (add_r64_imm8_effect_exact 0x2045d4 0x48 0xc4 0x28 (by decide) (by decide) (by decide))
      h.pc b2045d4 rfl rfl
    have z : Changed r k root 0x2045d8 4 ((reg (stage r k) 4) + (0x28#64)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 4,.flags,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i2045d8 : Site where
  pc := 0x2045d8
  step := fun s => s.pop 0x2045d9 3
  guard := fun s _ => Cell s.ram (s.g 4)
  sound := by
    intro r k root P s o h map u g
    exact u.pop (Low.pop o h (u.regs 4) (u.top g) 0x5b (by unfold PopOpcode; decide) (by decide) b2045d8)

def i2045d9 : Site where
  pc := 0x2045d9
  step := fun s => s.pop 0x2045db 12
  guard := fun s _ => Cell s.ram (s.g 4)
  sound := by
    intro r k root P s o h map u g
    exact u.pop (Low.popHi o h (u.regs 4) (u.top g) 0x5c (by unfold PopOpcode; decide) (by decide) b2045d9)

def i2045db : Site where
  pc := 0x2045db
  step := fun s => s.pop 0x2045dd 13
  guard := fun s _ => Cell s.ram (s.g 4)
  sound := by
    intro r k root P s o h map u g
    exact u.pop (Low.popHi o h (u.regs 4) (u.top g) 0x5d (by unfold PopOpcode; decide) (by decide) b2045db)

def i2045dd : Site where
  pc := 0x2045dd
  step := fun s => s.pop 0x2045df 14
  guard := fun s _ => Cell s.ram (s.g 4)
  sound := by
    intro r k root P s o h map u g
    exact u.pop (Low.popHi o h (u.regs 4) (u.top g) 0x5e (by unfold PopOpcode; decide) (by decide) b2045dd)

def i2045df : Site where
  pc := 0x2045df
  step := fun s => s.pop 0x2045e1 15
  guard := fun s _ => Cell s.ram (s.g 4)
  sound := by
    intro r k root P s o h map u g
    exact u.pop (Low.popHi o h (u.regs 4) (u.top g) 0x5f (by unfold PopOpcode; decide) (by decide) b2045df)

def i2045e1 : Site where
  pc := 0x2045e1
  step := fun s => s.pop 0x2045e2 5
  guard := fun s _ => Cell s.ram (s.g 4)
  sound := by
    intro r k root P s o h map u g
    exact u.pop (Low.pop o h (u.regs 4) (u.top g) 0x5d (by unfold PopOpcode; decide) (by decide) b2045e1)

def i2045e2 : Site where
  pc := 0x2045e2
  step := fun s => s.set (memLoad s.ram (s.g 4) 64) 4 (s.g 4 + 8)
  guard := fun s _ => Cell s.ram (s.g 4) ∧ (memLoad s.ram (s.g 4) 64).toNat < 2^32
  sound := by
    intro r k root P s o h map u g
    exact u.change (leave o h (u.regs 4) (u.top g.1) g.2 b2045e2) rfl

def i204e80 : Site where
  pc := 0x204e80
  step := fun s => (s.go 0x204e87).signal 4 (condHolds 4 (cmpSpec (memLoad s.ram (s.g 7 + 0x2c4) 32) (0x0#32)))
  guard := fun s _ => Readable s (s.g 7 + 0x2c4) 4
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 7 (.d32 0x2c4)).addr (stage r k) 0x204e87 = s.g 7 + 0x2c4 := by
      change reg (stage r k) 7 + 0x2c4 = _
      exact (by rw [u.regs])
    have rd := (u.backed g).busData
    rw [←addr] at rd
    obtain ⟨t,edge,e⟩ := plain h 0x204e87
      (cmp_m32_imm8_effect_step_data 0x204e80 (.base 7 (.d32 0x2c4)) (by decide) (by decide) (by decide) 0x0)
      (cmp_m32_imm8_effect_exact_data 0x204e80 (.base 7 (.d32 0x2c4)) (by decide) (by decide) (by decide) 0x0)
      ⟨h.pc,rd.limit,rd⟩ b204e80 rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    have f : flags t = cmpSpec (memLoad (stage r k).external ((AddrMode.base 7 (.d32 0x2c4)).addr (stage r k) 0x204e87) 32) (0x0#32) := exactFlags e.flags
    refine signal (u.keep z) ?_
    rw [cc,(Fetched.result edge o).next o]
    change condHolds 4 (flags t) = _
    rw [f]
    exact (by rw [Backed.load (n := 32) rd,stage_ram,addr,u.load 32 g])

def i204e87 : Site where
  pc := 0x204e87
  step := fun s => s.go (if s.bit then 0x204f96 else 0x204e8d)
  guard := fun s _ => s.test = 4
  sound := by
    intro r k root P s o h map u g
    exact u.keep (cond32 o h 4 0x109 s.bit (u.cond g (by decide)) b204e87 (by decide))

def i204e8d : Site where
  pc := 0x204e8d
  step := fun s => s.set 0x204e93 1 (((memLoad s.ram (s.g 7 + 0x2d4) 32)).setWidth 64)
  guard := fun s _ => Readable s (s.g 7 + 0x2d4) 4
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 7 (.d32 0x2d4)).addr (stage r k) 0x204e93 = s.g 7 + 0x2d4 := by
      change reg (stage r k) 7 + 0x2d4 = _
      exact (by rw [u.regs])
    have rd := (u.backed g).busData
    rw [←addr] at rd
    obtain ⟨t,edge,e⟩ := plain h 0x204e93
      (mov_r32_m32_low_effect_step_data 0x204e8d 1 (.base 7 (.d32 0x2d4)) (by decide) (by decide) (by decide))
      (mov_r32_m32_low_effect_exact_data 0x204e8d 1 (.base 7 (.d32 0x2d4)) (by decide) (by decide) (by decide))
      ⟨h.pc,rd.limit,rd⟩ b204e8d rfl rfl
    have z : Changed r k root 0x204e93 1 (((memLoad (stage r k).external ((AddrMode.base 7 (.d32 0x2d4)).addr (stage r k) 0x204e93) 32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [Backed.load (n := 32) rd,stage_ram,addr,u.load 32 g])

def i204e93 : Site where
  pc := 0x204e93
  step := fun s => s.set 0x204e9a 0 (BitVec.ofInt 64 ((s.g 1).toInt * (0x2068#64).toInt))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204e9a
      (imul_r64_r64_imm32_effect_step 0x204e93 0x48 (by decide) 0xc1 (by decide) 0x2068)
      (imul_r64_r64_imm32_effect_exact 0x204e93 0x48 (by decide) 0xc1 (by decide) 0x2068)
      h.pc b204e93 rfl rfl
    have z : Changed r k root 0x204e9a 0 (BitVec.ofInt 64 ((reg (stage r k) 1).toInt * (0x2068#64).toInt)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i204e9a : Site where
  pc := 0x204e9a
  step := fun s => (s.go 0x204ea1).signal 4 (condHolds 4 (cmpSpec (memLoad s.ram (s.g 0 + 0x222afc) 32) (0x0#32)))
  guard := fun s _ => Readable s (s.g 0 + 0x222afc) 4
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 0 (.d32 0x222afc)).addr (stage r k) 0x204ea1 = s.g 0 + 0x222afc := by
      change reg (stage r k) 0 + 0x222afc = _
      exact (by rw [u.regs])
    have rd := (u.backed g).busData
    rw [←addr] at rd
    obtain ⟨t,edge,e⟩ := plain h 0x204ea1
      (cmp_m32_imm8_effect_step_data 0x204e9a (.base 0 (.d32 0x222afc)) (by decide) (by decide) (by decide) 0x0)
      (cmp_m32_imm8_effect_exact_data 0x204e9a (.base 0 (.d32 0x222afc)) (by decide) (by decide) (by decide) 0x0)
      ⟨h.pc,rd.limit,rd⟩ b204e9a rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    have f : flags t = cmpSpec (memLoad (stage r k).external ((AddrMode.base 0 (.d32 0x222afc)).addr (stage r k) 0x204ea1) 32) (0x0#32) := exactFlags e.flags
    refine signal (u.keep z) ?_
    rw [cc,(Fetched.result edge o).next o]
    change condHolds 4 (flags t) = _
    rw [f]
    exact (by rw [Backed.load (n := 32) rd,stage_ram,addr,u.load 32 g])

def i204ea1 : Site where
  pc := 0x204ea1
  step := fun s => s.go (if s.bit then 0x204f9e else 0x204ea7)
  guard := fun s _ => s.test = 4
  sound := by
    intro r k root P s o h map u g
    exact u.keep (cond32 o h 4 0xf7 s.bit (u.cond g (by decide)) b204ea1 (by decide))

def i204ea7 : Site where
  pc := 0x204ea7
  step := fun s => s.push 0x204ea8 (s.g 5)
  guard := fun s P => StackSlot s P
  sound := by
    intro r k root P s o h map u g
    exact u.push g (Low.push o h (by rw [u.regs]) (u.cell g.cell) 0x55 (by unfold PushOpcode; decide) b204ea7) (u.regs _)

def i204ea8 : Site where
  pc := 0x204ea8
  step := fun s => s.set 0x204eab 5 ((s.g 4))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204eab
      (mov_r64_r64_effect_step 0x204ea8 0x48 0xe5 (by decide) (by decide))
      (mov_r64_r64_effect_exact 0x204ea8 0x48 0xe5 (by decide) (by decide))
      h.pc b204ea8 rfl rfl
    have z : Changed r k root 0x204eab 5 ((reg (stage r k) 4)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 5,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i204eab : Site where
  pc := 0x204eab
  step := fun s => s.push 0x204ead (s.g 15)
  guard := fun s P => StackSlot s P
  sound := by
    intro r k root P s o h map u g
    exact u.push g (Low.pushHi o h (by rw [u.regs]) (u.cell g.cell) 0x57 (by unfold PushOpcode; decide) b204eab) (u.regs _)

def i204ead : Site where
  pc := 0x204ead
  step := fun s => s.push 0x204eaf (s.g 14)
  guard := fun s P => StackSlot s P
  sound := by
    intro r k root P s o h map u g
    exact u.push g (Low.pushHi o h (by rw [u.regs]) (u.cell g.cell) 0x56 (by unfold PushOpcode; decide) b204ead) (u.regs _)

def i204eaf : Site where
  pc := 0x204eaf
  step := fun s => s.push 0x204eb1 (s.g 13)
  guard := fun s P => StackSlot s P
  sound := by
    intro r k root P s o h map u g
    exact u.push g (Low.pushHi o h (by rw [u.regs]) (u.cell g.cell) 0x55 (by unfold PushOpcode; decide) b204eaf) (u.regs _)

def i204eb1 : Site where
  pc := 0x204eb1
  step := fun s => s.push 0x204eb3 (s.g 12)
  guard := fun s P => StackSlot s P
  sound := by
    intro r k root P s o h map u g
    exact u.push g (Low.pushHi o h (by rw [u.regs]) (u.cell g.cell) 0x54 (by unfold PushOpcode; decide) b204eb1) (u.regs _)

def i204eb3 : Site where
  pc := 0x204eb3
  step := fun s => s.push 0x204eb4 (s.g 3)
  guard := fun s P => StackSlot s P
  sound := by
    intro r k root P s o h map u g
    exact u.push g (Low.push o h (by rw [u.regs]) (u.cell g.cell) 0x53 (by unfold PushOpcode; decide) b204eb3) (u.regs _)

def i204eb4 : Site where
  pc := 0x204eb4
  step := fun s => s.set 0x204eb8 4 ((s.g 4) - (0x38#64))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204eb8
      (sub_r64_imm8_effect_step 0x204eb4 0x48 0xec 0x38 (by decide) (by decide) (by decide))
      (sub_r64_imm8_effect_exact 0x204eb4 0x48 0xec 0x38 (by decide) (by decide) (by decide))
      h.pc b204eb4 rfl rfl
    have z : Changed r k root 0x204eb8 4 ((reg (stage r k) 4) - (0x38#64)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 4,.flags,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i204eb8 : Site where
  pc := 0x204eb8
  step := fun s => s.write 0x204ebf (0x6293ff) (0x0#8)
  guard := fun s P => WritableBytes s (0x6293ff) 1 P
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.rip 0x424540).addr (stage r k) 0x204ebf = 0x6293ff := by
      change 0x6293ff = _
      exact rfl
    have wr := u.writeOk g
    rw [←stage_ram,←addr] at wr
    obtain ⟨t,st⟩ := store h 0x204ebf (0x0#8) wr
      (mov_m8_imm8_effect_step_data 0x204eb8 (.rip 0x424540) (by decide) (by decide) (by decide) 0x0)
      (mov_m8_imm8_effect_exact_data 0x204eb8 (.rip 0x424540) (by decide) (by decide) (by decide) 0x0)
      ⟨h.pc,wr.valid root⟩ b204eb8 (by exact Lift.applyWrites_mem_external _ _ _) rfl
      (by intro j; simp [movM8Imm8Effect])
    rw [addr] at st
    exact u.store g o h.covered st (rfl)

def i204ebf : Site where
  pc := 0x204ebf
  step := fun s => s.set 0x204ec5 14 (((0xff#32)).setWidth 64)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204ec5
      (mov_r32_imm32_rex_effect_step 0x204ebf 0x41 0xbe (by decide) (by unfold MovImmOpcode; decide) 0xff)
      (mov_r32_imm32_rex_effect_exact 0x204ebf 0x41 0xbe (by decide) (by unfold MovImmOpcode; decide) 0xff)
      h.pc b204ebf rfl rfl
    have z : Changed r k root 0x204ec5 14 (((0xff#32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 14,.rip]; simp; exact ne) rfl)
    exact u.change z (rfl)

def i204ec5 : Site where
  pc := 0x204ec5
  step := fun s => (s.go 0x204ec7).signal 4 (((((s.g 1).setWidth 32) &&& ((s.g 1).setWidth 32)) == 0))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204ec7
      (test_r32_r32_effect_step 0x204ec5 0xc9 (by decide))
      (test_r32_r32_effect_exact 0x204ec5 0xc9 (by decide))
      h.pc b204ec5 rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    have f : (flags t).ZF = ((((reg (stage r k) 1).setWidth 32) &&& ((reg (stage r k) 1).setWidth 32)) == 0) := e.flags.2.2.2.1
    refine signal (u.keep z) ?_
    rw [cc,(Fetched.result edge o).next o]
    change (flags t).ZF = _
    rw [f]
    exact (by rw [u.regs])

def i204ec7 : Site where
  pc := 0x204ec7
  step := fun s => s.go (if (!s.bit) then 0x204ed6 else 0x204ec9)
  guard := fun s _ => s.test = 4
  sound := by
    intro r k root P s o h map u g
    exact u.keep (cond8 o h 5 0xd (!s.bit) (u.ne g) b204ec7 (by decide))

def i204ec9 : Site where
  pc := 0x204ec9
  step := fun s => s.write 0x204ed0 (0x6293fe) (0x2f#8)
  guard := fun s P => WritableBytes s (0x6293fe) 1 P
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.rip 0x42452e).addr (stage r k) 0x204ed0 = 0x6293fe := by
      change 0x6293fe = _
      exact rfl
    have wr := u.writeOk g
    rw [←stage_ram,←addr] at wr
    obtain ⟨t,st⟩ := store h 0x204ed0 (0x2f#8) wr
      (mov_m8_imm8_effect_step_data 0x204ec9 (.rip 0x42452e) (by decide) (by decide) (by decide) 0x2f)
      (mov_m8_imm8_effect_exact_data 0x204ec9 (.rip 0x42452e) (by decide) (by decide) (by decide) 0x2f)
      ⟨h.pc,wr.valid root⟩ b204ec9 (by exact Lift.applyWrites_mem_external _ _ _) rfl
      (by intro j; simp [movM8Imm8Effect])
    rw [addr] at st
    exact u.store g o h.covered st (rfl)

def i204ed0 : Site where
  pc := 0x204ed0
  step := fun s => s.set 0x204ed6 14 (((0xfe#32)).setWidth 64)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204ed6
      (mov_r32_imm32_rex_effect_step 0x204ed0 0x41 0xbe (by decide) (by unfold MovImmOpcode; decide) 0xfe)
      (mov_r32_imm32_rex_effect_exact 0x204ed0 0x41 0xbe (by decide) (by unfold MovImmOpcode; decide) 0xfe)
      h.pc b204ed0 rfl rfl
    have z : Changed r k root 0x204ed6 14 (((0xfe#32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 14,.rip]; simp; exact ne) rfl)
    exact u.change z (rfl)

def i204ed6 : Site where
  pc := 0x204ed6
  step := fun s => s.set 0x204edd 0 ((0xffffffffffffffea#64))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204edd
      (mov_r64_imm32_effect_step 0x204ed6 0x48 0xc0 (by decide) (by decide) (by decide) 0xffffffea)
      (mov_r64_imm32_effect_exact 0x204ed6 0x48 0xc0 (by decide) (by decide) (by decide) 0xffffffea)
      h.pc b204ed6 rfl rfl
    have z : Changed r k root 0x204edd 0 ((0xffffffffffffffea#64)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl)
    exact u.change z (rfl)

def i204edd : Site where
  pc := 0x204edd
  step := fun s => (s.go 0x204edf).signal 4 (((((s.g 1).setWidth 32) &&& ((s.g 1).setWidth 32)) == 0))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204edf
      (test_r32_r32_effect_step 0x204edd 0xc9 (by decide))
      (test_r32_r32_effect_exact 0x204edd 0xc9 (by decide))
      h.pc b204edd rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    have f : (flags t).ZF = ((((reg (stage r k) 1).setWidth 32) &&& ((reg (stage r k) 1).setWidth 32)) == 0) := e.flags.2.2.2.1
    refine signal (u.keep z) ?_
    rw [cc,(Fetched.result edge o).next o]
    change (flags t).ZF = _
    rw [f]
    exact (by rw [u.regs])

def i204edf : Site where
  pc := 0x204edf
  step := fun s => (s.set 0x204ee2 3 (mergeGPR 8 (if s.bit then 1#8 else 0#8) (s.g 3))).signal s.test s.bit
  guard := fun s _ => s.test = 4
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204ee2
      (setcc_r8_effect_step 0x204edf 4 0xc3 (by decide) (by decide) s.bit)
      (setcc_r8_effect_exact 0x204edf 4 0xc3 (by decide) (by decide) s.bit)
      ⟨h.pc,(u.cond g (by decide))⟩ b204edf rfl rfl
    have z : Changed r k root 0x204ee2 3 (mergeGPR 8 (if s.bit then 1#8 else 0#8) (reg (stage r k) 3)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 3,.rip]; simp; exact ne) rfl)
    refine carry u (u.change z (by rw [u.regs])) ?_
    rw [(Fetched.result edge o).next o]
    exact e.agrees.agree .flags (by simp) rfl

def i204ee2 : Site where
  pc := 0x204ee2
  step := fun s => s.go (if s.bit then 0x204fc0 else 0x204ee8)
  guard := fun s _ => s.test = 4
  sound := by
    intro r k root P s o h map u g
    exact u.keep (cond32 o h 4 0xd8 s.bit (u.cond g (by decide)) b204ee2 (by decide))

def i204ee8 : Site where
  pc := 0x204ee8
  step := fun s => s.write 0x204eec (s.g 5 + 0xffffffffffffffc0) (s.g 2)
  guard := fun s P => WritableBytes s (s.g 5 + 0xffffffffffffffc0) 8 P
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 5 (.d8 0xc0)).addr (stage r k) 0x204eec = s.g 5 + 0xffffffffffffffc0 := by
      change reg (stage r k) 5 + 0xffffffffffffffc0 = _
      exact (by rw [u.regs])
    have wr := u.writeOk g
    rw [←stage_ram,←addr] at wr
    obtain ⟨t,st⟩ := store h 0x204eec (reg (stage r k) 2) wr
      (mov_m64_r64_effect_step_data 0x204ee8 0x48 (by decide) 2 (.base 5 (.d8 0xc0)) (by decide) (by decide) (by decide))
      (mov_m64_r64_effect_exact_data 0x204ee8 0x48 (by decide) 2 (.base 5 (.d8 0xc0)) (by decide) (by decide) (by decide))
      ⟨h.pc,wr.valid root⟩ b204ee8 (by exact Lift.applyWrites_mem_external _ _ _) rfl
      (by intro j; simp [movM64R64Effect])
    rw [addr] at st
    exact u.store g o h.covered st (by rw [u.regs])

def i204eec : Site where
  pc := 0x204eec
  step := fun s => s.write 0x204ef0 (s.g 5 + 0xffffffffffffffb8) (s.g 7)
  guard := fun s P => WritableBytes s (s.g 5 + 0xffffffffffffffb8) 8 P
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 5 (.d8 0xb8)).addr (stage r k) 0x204ef0 = s.g 5 + 0xffffffffffffffb8 := by
      change reg (stage r k) 5 + 0xffffffffffffffb8 = _
      exact (by rw [u.regs])
    have wr := u.writeOk g
    rw [←stage_ram,←addr] at wr
    obtain ⟨t,st⟩ := store h 0x204ef0 (reg (stage r k) 7) wr
      (mov_m64_r64_effect_step_data 0x204eec 0x48 (by decide) 7 (.base 5 (.d8 0xb8)) (by decide) (by decide) (by decide))
      (mov_m64_r64_effect_exact_data 0x204eec 0x48 (by decide) 7 (.base 5 (.d8 0xb8)) (by decide) (by decide) (by decide))
      ⟨h.pc,wr.valid root⟩ b204eec (by exact Lift.applyWrites_mem_external _ _ _) rfl
      (by intro j; simp [movM64R64Effect])
    rw [addr] at st
    exact u.store g o h.covered st (by rw [u.regs])

def i204ef0 : Site where
  pc := 0x204ef0
  step := fun s => s.write 0x204ef4 (s.g 5 + 0xffffffffffffffb0) (s.g 6)
  guard := fun s P => WritableBytes s (s.g 5 + 0xffffffffffffffb0) 8 P
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 5 (.d8 0xb0)).addr (stage r k) 0x204ef4 = s.g 5 + 0xffffffffffffffb0 := by
      change reg (stage r k) 5 + 0xffffffffffffffb0 = _
      exact (by rw [u.regs])
    have wr := u.writeOk g
    rw [←stage_ram,←addr] at wr
    obtain ⟨t,st⟩ := store h 0x204ef4 (reg (stage r k) 6) wr
      (mov_m64_r64_effect_step_data 0x204ef0 0x48 (by decide) 6 (.base 5 (.d8 0xb0)) (by decide) (by decide) (by decide))
      (mov_m64_r64_effect_exact_data 0x204ef0 0x48 (by decide) 6 (.base 5 (.d8 0xb0)) (by decide) (by decide) (by decide))
      ⟨h.pc,wr.valid root⟩ b204ef0 (by exact Lift.applyWrites_mem_external _ _ _) rfl
      (by intro j; simp [movM64R64Effect])
    rw [addr] at st
    exact u.store g o h.covered st (by rw [u.regs])

def i204ef4 : Site where
  pc := 0x204ef4
  step := fun s => s.set 0x204efa 15 (((0x100#32)).setWidth 64)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204efa
      (mov_r32_imm32_rex_effect_step 0x204ef4 0x41 0xbf (by decide) (by unfold MovImmOpcode; decide) 0x100)
      (mov_r32_imm32_rex_effect_exact 0x204ef4 0x41 0xbf (by decide) (by unfold MovImmOpcode; decide) 0x100)
      h.pc b204ef4 rfl rfl
    have z : Changed r k root 0x204efa 15 (((0x100#32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 15,.rip]; simp; exact ne) rfl)
    exact u.change z (rfl)

def i204efa : Site where
  pc := 0x204efa
  step := fun s => s.write 0x204efe (s.g 5 + 0xffffffffffffffc8) (s.g 14)
  guard := fun s P => WritableBytes s (s.g 5 + 0xffffffffffffffc8) 8 P
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 5 (.d8 0xc8)).addr (stage r k) 0x204efe = s.g 5 + 0xffffffffffffffc8 := by
      change reg (stage r k) 5 + 0xffffffffffffffc8 = _
      exact (by rw [u.regs])
    have wr := u.writeOk g
    rw [←stage_ram,←addr] at wr
    obtain ⟨t,st⟩ := store h 0x204efe (reg (stage r k) 14) wr
      (mov_m64_r64_effect_step_data 0x204efa 0x4c (by decide) 6 (.base 5 (.d8 0xc8)) (by decide) (by decide) (by decide))
      (mov_m64_r64_effect_exact_data 0x204efa 0x4c (by decide) 6 (.base 5 (.d8 0xc8)) (by decide) (by decide) (by decide))
      ⟨h.pc,wr.valid root⟩ b204efa (by exact Lift.applyWrites_mem_external _ _ _) rfl
      (by intro j; simp [movM64R64Effect])
    rw [addr] at st
    exact u.store g o h.covered st (by rw [u.regs])

def i204efe : Site where
  pc := 0x204efe
  step := fun s => s.go 0x204f00
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    exact u.keep (Transfer.alignBytes o h b204efe)

def i204f00 : Site where
  pc := 0x204f00
  step := fun s => s.set 0x204f02 0 ((((s.g 1).setWidth 32)).setWidth 64)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204f02
      (mov_r32_r32_effect_step 0x204f00 0xc8 (by decide))
      (mov_r32_r32_effect_exact 0x204f00 0xc8 (by decide))
      h.pc b204f00 rfl rfl
    have z : Changed r k root 0x204f02 0 ((((reg (stage r k) 1).setWidth 32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i204f02 : Site where
  pc := 0x204f02
  step := fun s => s.set 0x204f09 0 (BitVec.ofInt 64 ((s.g 0).toInt * (0x2068#64).toInt))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204f09
      (imul_r64_r64_imm32_effect_step 0x204f02 0x48 (by decide) 0xc0 (by decide) 0x2068)
      (imul_r64_r64_imm32_effect_exact 0x204f02 0x48 (by decide) 0xc0 (by decide) 0x2068)
      h.pc b204f02 rfl rfl
    have z : Changed r k root 0x204f09 0 (BitVec.ofInt 64 ((reg (stage r k) 0).toInt * (0x2068#64).toInt)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i204f09 : Site where
  pc := 0x204f09
  step := fun s => s.write 0x204f0d (s.g 5 + 0xffffffffffffffa8) (s.g 0)
  guard := fun s P => WritableBytes s (s.g 5 + 0xffffffffffffffa8) 8 P
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 5 (.d8 0xa8)).addr (stage r k) 0x204f0d = s.g 5 + 0xffffffffffffffa8 := by
      change reg (stage r k) 5 + 0xffffffffffffffa8 = _
      exact (by rw [u.regs])
    have wr := u.writeOk g
    rw [←stage_ram,←addr] at wr
    obtain ⟨t,st⟩ := store h 0x204f0d (reg (stage r k) 0) wr
      (mov_m64_r64_effect_step_data 0x204f09 0x48 (by decide) 0 (.base 5 (.d8 0xa8)) (by decide) (by decide) (by decide))
      (mov_m64_r64_effect_exact_data 0x204f09 0x48 (by decide) 0 (.base 5 (.d8 0xa8)) (by decide) (by decide) (by decide))
      ⟨h.pc,wr.valid root⟩ b204f09 (by exact Lift.applyWrites_mem_external _ _ _) rfl
      (by intro j; simp [movM64R64Effect])
    rw [addr] at st
    exact u.store g o h.covered st (by rw [u.regs])

def i204f0d : Site where
  pc := 0x204f0d
  step := fun s => s.set 0x204f14 13 ((s.g 0 + 0x222b08))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204f14
      (lea_r64_effect_step 0x204f0d 0x4c (by decide) 5 (.base 0 (.d32 0x222b08)) (by decide) (by decide) (by decide))
      (lea_r64_effect_exact 0x204f0d 0x4c (by decide) 5 (.base 0 (.d32 0x222b08)) (by decide) (by decide) (by decide))
      h.pc b204f0d rfl rfl
    have z : Changed r k root 0x204f14 13 ((reg (stage r k) 0 + 0x222b08)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 13,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i204f14 : Site where
  pc := 0x204f14
  step := fun s => s.set 0x204f19 6 (((0x3c#32)).setWidth 64)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204f19
      (mov_r32_imm32_effect_step 0x204f14 0xbe (by unfold MovImmOpcode; decide) 0x3c)
      (mov_r32_imm32_effect_exact 0x204f14 0xbe (by unfold MovImmOpcode; decide) 0x3c)
      h.pc b204f14 rfl rfl
    have z : Changed r k root 0x204f19 6 (((0x3c#32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl)
    exact u.change z (rfl)

def i204f19 : Site where
  pc := 0x204f19
  step := fun s => s.set 0x204f1c 7 ((s.g 13))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204f1c
      (mov_r64_r64_effect_step 0x204f19 0x4c 0xef (by decide) (by decide))
      (mov_r64_r64_effect_exact 0x204f19 0x4c 0xef (by decide) (by decide))
      h.pc b204f19 rfl rfl
    have z : Changed r k root 0x204f1c 7 ((reg (stage r k) 13)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i204f1c : Site where
  pc := 0x204f1c
  step := fun s => s.set 0x204f1f 12 ((s.g 1))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204f1f
      (mov_r64_r64_effect_step 0x204f1c 0x49 0xcc (by decide) (by decide))
      (mov_r64_r64_effect_exact 0x204f1c 0x49 0xcc (by decide) (by decide))
      h.pc b204f1c rfl rfl
    have z : Changed r k root 0x204f1f 12 ((reg (stage r k) 1)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 12,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i204f1f : Site where
  pc := 0x204f1f
  step := fun s => s.push 0x206ff0 0x204f24
  guard := fun s P => StackSlot s P
  sound := by
    intro r k root P s o h map u g
    exact u.push g (call o h (by rw [u.regs]) (u.cell g.cell) 0x20cc b204f1f (by decide)) rfl

def i204f24 : Site where
  pc := 0x204f24
  step := fun s => s.set 0x204f27 1 ((s.g 12))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204f27
      (mov_r64_r64_effect_step 0x204f24 0x4c 0xe1 (by decide) (by decide))
      (mov_r64_r64_effect_exact 0x204f24 0x4c 0xe1 (by decide) (by decide))
      h.pc b204f24 rfl rfl
    have z : Changed r k root 0x204f27 1 ((reg (stage r k) 12)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i204f27 : Site where
  pc := 0x204f27
  step := fun s => s.set 0x204f2b 12 ((s.g 0 + 0x1))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204f2b
      (lea_r64_effect_step 0x204f27 0x4c (by decide) 4 (.base 0 (.d8 0x1)) (by decide) (by decide) (by decide))
      (lea_r64_effect_exact 0x204f27 0x4c (by decide) 4 (.base 0 (.d8 0x1)) (by decide) (by decide) (by decide))
      h.pc b204f27 rfl rfl
    have z : Changed r k root 0x204f2b 12 ((reg (stage r k) 0 + 0x1)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 12,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i204f2b : Site where
  pc := 0x204f2b
  step := fun s => (s.go 0x204f2e).signal 7 (condHolds 7 (cmpSpec (s.g 12) (s.g 14)))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204f2e
      (cmp_r64_r64_effect_step 0x204f2b 0x4d 0xf4 (by decide) (by decide))
      (cmp_r64_r64_effect_exact 0x204f2b 0x4d 0xf4 (by decide) (by decide))
      h.pc b204f2b rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    have f : flags t = cmpSpec (reg (stage r k) 12) (reg (stage r k) 14) := exactFlags e.flags
    refine signal (u.keep z) ?_
    rw [cc,(Fetched.result edge o).next o]
    change condHolds 7 (flags t) = _
    rw [f]
    exact (by rw [u.regs,u.regs])

def i204f2e : Site where
  pc := 0x204f2e
  step := fun s => s.go (if s.bit then 0x204f67 else 0x204f30)
  guard := fun s _ => s.test = 7
  sound := by
    intro r k root P s o h map u g
    exact u.keep (cond8 o h 7 0x37 s.bit (u.cond g (by decide)) b204f2e (by decide))

def i204f30 : Site where
  pc := 0x204f30
  step := fun s => s.write 0x204f33 (s.g 5 + 0xffffffffffffffd7) ((s.g 3).setWidth 8)
  guard := fun s P => WritableBytes s (s.g 5 + 0xffffffffffffffd7) 1 P
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 5 (.d8 0xd7)).addr (stage r k) 0x204f33 = s.g 5 + 0xffffffffffffffd7 := by
      change reg (stage r k) 5 + 0xffffffffffffffd7 = _
      exact (by rw [u.regs])
    have wr := u.writeOk g
    rw [←stage_ram,←addr] at wr
    obtain ⟨t,st⟩ := store h 0x204f33 ((reg (stage r k) 3).setWidth 8) wr
      (mov_m8_r8_effect_step_data 0x204f30 3 (by decide) (.base 5 (.d8 0xd7)) (by decide) (by decide) (by decide))
      (mov_m8_r8_effect_exact_data 0x204f30 3 (by decide) (.base 5 (.d8 0xd7)) (by decide) (by decide) (by decide))
      ⟨h.pc,wr.valid root⟩ b204f30 (by exact Lift.applyWrites_mem_external _ _ _) rfl
      (by intro j; simp [movM8R8Effect])
    rw [addr] at st
    exact u.store g o h.covered st (by rw [u.regs])

def i204f33 : Site where
  pc := 0x204f33
  step := fun s => s.set 0x204f36 3 ((s.g 14))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204f36
      (mov_r64_r64_effect_step 0x204f33 0x4c 0xf3 (by decide) (by decide))
      (mov_r64_r64_effect_exact 0x204f33 0x4c 0xf3 (by decide) (by decide))
      h.pc b204f33 rfl rfl
    have z : Changed r k root 0x204f36 3 ((reg (stage r k) 14)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 3,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i204f36 : Site where
  pc := 0x204f36
  step := fun s => s.set 0x204f39 3 ((s.g 3) - (s.g 0))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204f39
      (sub_r64_r64_effect_step 0x204f36 0x48 0xc3 (by decide) (by decide))
      (sub_r64_r64_effect_exact 0x204f36 0x48 0xc3 (by decide) (by decide))
      h.pc b204f36 rfl rfl
    have z : Changed r k root 0x204f39 3 ((reg (stage r k) 3) - (reg (stage r k) 0)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 3,.flags,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs,u.regs])

def i204f39 : Site where
  pc := 0x204f39
  step := fun s => s.set 0x204f40 7 ((s.g 3 + 0x629300))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204f40
      (lea_r64_effect_step 0x204f39 0x48 (by decide) 7 (.base 3 (.d32 0x629300)) (by decide) (by decide) (by decide))
      (lea_r64_effect_exact 0x204f39 0x48 (by decide) 7 (.base 3 (.d32 0x629300)) (by decide) (by decide) (by decide))
      h.pc b204f39 rfl rfl
    have z : Changed r k root 0x204f40 7 ((reg (stage r k) 3 + 0x629300)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i204f40 : Site where
  pc := 0x204f40
  step := fun s => s.set 0x204f43 6 ((s.g 13))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204f43
      (mov_r64_r64_effect_step 0x204f40 0x4c 0xee (by decide) (by decide))
      (mov_r64_r64_effect_exact 0x204f40 0x4c 0xee (by decide) (by decide))
      h.pc b204f40 rfl rfl
    have z : Changed r k root 0x204f43 6 ((reg (stage r k) 13)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i204f43 : Site where
  pc := 0x204f43
  step := fun s => s.set 0x204f46 2 ((s.g 0))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204f46
      (mov_r64_r64_effect_step 0x204f43 0x48 0xc2 (by decide) (by decide))
      (mov_r64_r64_effect_exact 0x204f43 0x48 0xc2 (by decide) (by decide))
      h.pc b204f43 rfl rfl
    have z : Changed r k root 0x204f46 2 ((reg (stage r k) 0)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i204f46 : Site where
  pc := 0x204f46
  step := fun s => s.push 0x206e60 0x204f4b
  guard := fun s P => StackSlot s P
  sound := by
    intro r k root P s o h map u g
    exact u.push g (call o h (by rw [u.regs]) (u.cell g.cell) 0x1f15 b204f46 (by decide)) rfl

def i204f4b : Site where
  pc := 0x204f4b
  step := fun s => s.write 0x204f52 (s.g 3 + 0x6292ff) (0x2f#8)
  guard := fun s P => WritableBytes s (s.g 3 + 0x6292ff) 1 P
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 3 (.d32 0x6292ff)).addr (stage r k) 0x204f52 = s.g 3 + 0x6292ff := by
      change reg (stage r k) 3 + 0x6292ff = _
      exact (by rw [u.regs])
    have wr := u.writeOk g
    rw [←stage_ram,←addr] at wr
    obtain ⟨t,st⟩ := store h 0x204f52 (0x2f#8) wr
      (mov_m8_imm8_effect_step_data 0x204f4b (.base 3 (.d32 0x6292ff)) (by decide) (by decide) (by decide) 0x2f)
      (mov_m8_imm8_effect_exact_data 0x204f4b (.base 3 (.d32 0x6292ff)) (by decide) (by decide) (by decide) 0x2f)
      ⟨h.pc,wr.valid root⟩ b204f4b (by exact Lift.applyWrites_mem_external _ _ _) rfl
      (by intro j; simp [movM8Imm8Effect])
    rw [addr] at st
    exact u.store g o h.covered st (rfl)

def i204f52 : Site where
  pc := 0x204f52
  step := fun s => s.set 0x204f55 3 ((s.g 3) - 1)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204f55
      (dec_r64_effect_step 0x204f52 0x48 0xcb (by decide) (by decide) (by decide))
      (dec_r64_effect_exact 0x204f52 0x48 0xcb (by decide) (by decide) (by decide))
      h.pc b204f52 rfl rfl
    have z : Changed r k root 0x204f55 3 ((reg (stage r k) 3) - 1) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 3,.flags,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i204f55 : Site where
  pc := 0x204f55
  step := fun s => s.write 0x204f59 (s.g 5 + 0xffffffffffffffc8) (s.g 3)
  guard := fun s P => WritableBytes s (s.g 5 + 0xffffffffffffffc8) 8 P
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 5 (.d8 0xc8)).addr (stage r k) 0x204f59 = s.g 5 + 0xffffffffffffffc8 := by
      change reg (stage r k) 5 + 0xffffffffffffffc8 = _
      exact (by rw [u.regs])
    have wr := u.writeOk g
    rw [←stage_ram,←addr] at wr
    obtain ⟨t,st⟩ := store h 0x204f59 (reg (stage r k) 3) wr
      (mov_m64_r64_effect_step_data 0x204f55 0x48 (by decide) 3 (.base 5 (.d8 0xc8)) (by decide) (by decide) (by decide))
      (mov_m64_r64_effect_exact_data 0x204f55 0x48 (by decide) 3 (.base 5 (.d8 0xc8)) (by decide) (by decide) (by decide))
      ⟨h.pc,wr.valid root⟩ b204f55 (by exact Lift.applyWrites_mem_external _ _ _) rfl
      (by intro j; simp [movM64R64Effect])
    rw [addr] at st
    exact u.store g o h.covered st (by rw [u.regs])

def i204f59 : Site where
  pc := 0x204f59
  step := fun s => s.set 0x204f5d 3 (((memLoad s.ram (s.g 5 + 0xffffffffffffffd7) 8).setWidth 32).setWidth 64)
  guard := fun s _ => Readable s (s.g 5 + 0xffffffffffffffd7) 1
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 5 (.d8 0xd7)).addr (stage r k) 0x204f5d = s.g 5 + 0xffffffffffffffd7 := by
      change reg (stage r k) 5 + 0xffffffffffffffd7 = _
      exact (by rw [u.regs])
    have rd := (u.backed g).busData
    rw [←addr] at rd
    obtain ⟨t,edge,e⟩ := plain h 0x204f5d
      (movzx_r32_m8_effect_step_data 0x204f59 3 (.base 5 (.d8 0xd7)) (by decide) (by decide) (by decide))
      (movzx_r32_m8_effect_exact_data 0x204f59 3 (.base 5 (.d8 0xd7)) (by decide) (by decide) (by decide))
      ⟨h.pc,rd.limit,rd⟩ b204f59 rfl rfl
    have z : Changed r k root 0x204f5d 3 (((memLoad (stage r k).external ((AddrMode.base 5 (.d8 0xd7)).addr (stage r k) 0x204f5d) 8).setWidth 32).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 3,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [Backed.load (n := 8) rd,stage_ram,addr,u.load 8 g])

def i204f5d : Site where
  pc := 0x204f5d
  step := fun s => s.set 0x204f61 0 ((memLoad s.ram (s.g 5 + 0xffffffffffffffa8) 64))
  guard := fun s _ => Readable s (s.g 5 + 0xffffffffffffffa8) 8
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 5 (.d8 0xa8)).addr (stage r k) 0x204f61 = s.g 5 + 0xffffffffffffffa8 := by
      change reg (stage r k) 5 + 0xffffffffffffffa8 = _
      exact (by rw [u.regs])
    have rd := (u.backed g).busData
    rw [←addr] at rd
    obtain ⟨t,edge,e⟩ := plain h 0x204f61
      (mov_r64_m64_effect_step_data 0x204f5d 0x48 (by decide) 0 (.base 5 (.d8 0xa8)) (by decide) (by decide) (by decide))
      (mov_r64_m64_effect_exact_data 0x204f5d 0x48 (by decide) 0 (.base 5 (.d8 0xa8)) (by decide) (by decide) (by decide))
      ⟨h.pc,rd.limit,rd⟩ b204f5d rfl rfl
    have z : Changed r k root 0x204f61 0 ((memLoad (stage r k).external ((AddrMode.base 5 (.d8 0xa8)).addr (stage r k) 0x204f61) 64)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [Backed.load (n := 64) rd,stage_ram,addr,u.load 64 g])

def i204f61 : Site where
  pc := 0x204f61
  step := fun s => s.set 0x204f67 1 (((memLoad s.ram (s.g 0 + 0x222af8) 32)).setWidth 64)
  guard := fun s _ => Readable s (s.g 0 + 0x222af8) 4
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 0 (.d32 0x222af8)).addr (stage r k) 0x204f67 = s.g 0 + 0x222af8 := by
      change reg (stage r k) 0 + 0x222af8 = _
      exact (by rw [u.regs])
    have rd := (u.backed g).busData
    rw [←addr] at rd
    obtain ⟨t,edge,e⟩ := plain h 0x204f67
      (mov_r32_m32_low_effect_step_data 0x204f61 1 (.base 0 (.d32 0x222af8)) (by decide) (by decide) (by decide))
      (mov_r32_m32_low_effect_exact_data 0x204f61 1 (.base 0 (.d32 0x222af8)) (by decide) (by decide) (by decide))
      ⟨h.pc,rd.limit,rd⟩ b204f61 rfl rfl
    have z : Changed r k root 0x204f67 1 (((memLoad (stage r k).external ((AddrMode.base 0 (.d32 0x222af8)).addr (stage r k) 0x204f67) 32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [Backed.load (n := 32) rd,stage_ram,addr,u.load 32 g])

def i204f67 : Site where
  pc := 0x204f67
  step := fun s => (s.go 0x204f6a).signal 7 (condHolds 7 (cmpSpec (s.g 12) (s.g 14)))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204f6a
      (cmp_r64_r64_effect_step 0x204f67 0x4d 0xf4 (by decide) (by decide))
      (cmp_r64_r64_effect_exact 0x204f67 0x4d 0xf4 (by decide) (by decide))
      h.pc b204f67 rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    have f : flags t = cmpSpec (reg (stage r k) 12) (reg (stage r k) 14) := exactFlags e.flags
    refine signal (u.keep z) ?_
    rw [cc,(Fetched.result edge o).next o]
    change condHolds 7 (flags t) = _
    rw [f]
    exact (by rw [u.regs,u.regs])

def i204f6a : Site where
  pc := 0x204f6a
  step := fun s => s.go (if s.bit then 0x204fa6 else 0x204f6c)
  guard := fun s _ => s.test = 7
  sound := by
    intro r k root P s o h map u g
    exact u.keep (cond8 o h 7 0x3a s.bit (u.cond g (by decide)) b204f6a (by decide))

def i204f6c : Site where
  pc := 0x204f6c
  step := fun s => (s.go 0x204f6e).signal 4 (((((s.g 1).setWidth 32) &&& ((s.g 1).setWidth 32)) == 0))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204f6e
      (test_r32_r32_effect_step 0x204f6c 0xc9 (by decide))
      (test_r32_r32_effect_exact 0x204f6c 0xc9 (by decide))
      h.pc b204f6c rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    have f : (flags t).ZF = ((((reg (stage r k) 1).setWidth 32) &&& ((reg (stage r k) 1).setWidth 32)) == 0) := e.flags.2.2.2.1
    refine signal (u.keep z) ?_
    rw [cc,(Fetched.result edge o).next o]
    change (flags t).ZF = _
    rw [f]
    exact (by rw [u.regs])

def i204f6e : Site where
  pc := 0x204f6e
  step := fun s => (s.set 0x204f71 3 (mergeGPR 8 (if s.bit then 1#8 else 0#8) (s.g 3))).signal s.test s.bit
  guard := fun s _ => s.test = 4
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204f71
      (setcc_r8_effect_step 0x204f6e 4 0xc3 (by decide) (by decide) s.bit)
      (setcc_r8_effect_exact 0x204f6e 4 0xc3 (by decide) (by decide) s.bit)
      ⟨h.pc,(u.cond g (by decide))⟩ b204f6e rfl rfl
    have z : Changed r k root 0x204f71 3 (mergeGPR 8 (if s.bit then 1#8 else 0#8) (reg (stage r k) 3)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 3,.rip]; simp; exact ne) rfl)
    refine carry u (u.change z (by rw [u.regs])) ?_
    rw [(Fetched.result edge o).next o]
    exact e.agrees.agree .flags (by simp) rfl

def i204f71 : Site where
  pc := 0x204f71
  step := fun s => s.go (if s.bit then 0x204fa6 else 0x204f73)
  guard := fun s _ => s.test = 4
  sound := by
    intro r k root P s o h map u g
    exact u.keep (cond8 o h 4 0x33 s.bit (u.cond g (by decide)) b204f71 (by decide))

def i204f73 : Site where
  pc := 0x204f73
  step := fun s => s.set 0x204f77 14 ((memLoad s.ram (s.g 5 + 0xffffffffffffffc8) 64))
  guard := fun s _ => Readable s (s.g 5 + 0xffffffffffffffc8) 8
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 5 (.d8 0xc8)).addr (stage r k) 0x204f77 = s.g 5 + 0xffffffffffffffc8 := by
      change reg (stage r k) 5 + 0xffffffffffffffc8 = _
      exact (by rw [u.regs])
    have rd := (u.backed g).busData
    rw [←addr] at rd
    obtain ⟨t,edge,e⟩ := plain h 0x204f77
      (mov_r64_m64_effect_step_data 0x204f73 0x4c (by decide) 6 (.base 5 (.d8 0xc8)) (by decide) (by decide) (by decide))
      (mov_r64_m64_effect_exact_data 0x204f73 0x4c (by decide) 6 (.base 5 (.d8 0xc8)) (by decide) (by decide) (by decide))
      ⟨h.pc,rd.limit,rd⟩ b204f73 rfl rfl
    have z : Changed r k root 0x204f77 14 ((memLoad (stage r k).external ((AddrMode.base 5 (.d8 0xc8)).addr (stage r k) 0x204f77) 64)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 14,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [Backed.load (n := 64) rd,stage_ram,addr,u.load 64 g])

def i204f77 : Site where
  pc := 0x204f77
  step := fun s => (s.set 0x204f7a 15 ((((s.g 15).setWidth 32) - 1).setWidth 64)).signal 4 ((((s.g 15).setWidth 32) - 1 == 0))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204f7a
      (dec_r32_rex_effect_step 0x204f77 0x41 0xcf (by decide) (by decide) (by decide))
      (dec_r32_rex_effect_exact 0x204f77 0x41 0xcf (by decide) (by decide) (by decide))
      h.pc b204f77 rfl rfl
    have z : Changed r k root 0x204f7a 15 ((((reg (stage r k) 15).setWidth 32) - 1).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 15,.flags,.rip]; simp; exact ne) rfl)
    refine signal (u.change z (by rw [u.regs])) ?_
    rw [cc,(Fetched.result edge o).next o]
    have f : (flags t).ZF = (((reg (stage r k) 15).setWidth 32) - 1 == 0) := e.flags.2.2.2.1
    change (flags t).ZF = _
    rw [f]
    exact (by rw [u.regs])

def i204f7a : Site where
  pc := 0x204f7a
  step := fun s => s.go (if (!s.bit) then 0x204f00 else 0x204f7c)
  guard := fun s _ => s.test = 4
  sound := by
    intro r k root P s o h map u g
    exact u.keep (cond8 o h 5 0x84 (!s.bit) (u.ne g) b204f7a (by decide))

def i204f9e : Site where
  pc := 0x204f9e
  step := fun s => s.set 0x204fa5 0 ((0xfffffffffffffffe#64))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204fa5
      (mov_r64_imm32_effect_step 0x204f9e 0x48 0xc0 (by decide) (by decide) (by decide) 0xfffffffe)
      (mov_r64_imm32_effect_exact 0x204f9e 0x48 0xc0 (by decide) (by decide) (by decide) 0xfffffffe)
      h.pc b204f9e rfl rfl
    have z : Changed r k root 0x204fa5 0 ((0xfffffffffffffffe#64)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl)
    exact u.change z (rfl)

def i204fa5 : Site where
  pc := 0x204fa5
  step := fun s => s.set (memLoad s.ram (s.g 4) 64) 4 (s.g 4 + 8)
  guard := fun s _ => Cell s.ram (s.g 4) ∧ (memLoad s.ram (s.g 4) 64).toNat < 2^32
  sound := by
    intro r k root P s o h map u g
    exact u.change (leave o h (u.regs 4) (u.top g.1) g.2 b204fa5) rfl

def i204fa6 : Site where
  pc := 0x204fa6
  step := fun s => s.set 0x204faa 6 ((memLoad s.ram (s.g 5 + 0xffffffffffffffb0) 64))
  guard := fun s _ => Readable s (s.g 5 + 0xffffffffffffffb0) 8
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 5 (.d8 0xb0)).addr (stage r k) 0x204faa = s.g 5 + 0xffffffffffffffb0 := by
      change reg (stage r k) 5 + 0xffffffffffffffb0 = _
      exact (by rw [u.regs])
    have rd := (u.backed g).busData
    rw [←addr] at rd
    obtain ⟨t,edge,e⟩ := plain h 0x204faa
      (mov_r64_m64_effect_step_data 0x204fa6 0x48 (by decide) 6 (.base 5 (.d8 0xb0)) (by decide) (by decide) (by decide))
      (mov_r64_m64_effect_exact_data 0x204fa6 0x48 (by decide) 6 (.base 5 (.d8 0xb0)) (by decide) (by decide) (by decide))
      ⟨h.pc,rd.limit,rd⟩ b204fa6 rfl rfl
    have z : Changed r k root 0x204faa 6 ((memLoad (stage r k).external ((AddrMode.base 5 (.d8 0xb0)).addr (stage r k) 0x204faa) 64)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [Backed.load (n := 64) rd,stage_ram,addr,u.load 64 g])

def i204faa : Site where
  pc := 0x204faa
  step := fun s => s.set 0x204fae 7 ((memLoad s.ram (s.g 5 + 0xffffffffffffffb8) 64))
  guard := fun s _ => Readable s (s.g 5 + 0xffffffffffffffb8) 8
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 5 (.d8 0xb8)).addr (stage r k) 0x204fae = s.g 5 + 0xffffffffffffffb8 := by
      change reg (stage r k) 5 + 0xffffffffffffffb8 = _
      exact (by rw [u.regs])
    have rd := (u.backed g).busData
    rw [←addr] at rd
    obtain ⟨t,edge,e⟩ := plain h 0x204fae
      (mov_r64_m64_effect_step_data 0x204faa 0x48 (by decide) 7 (.base 5 (.d8 0xb8)) (by decide) (by decide) (by decide))
      (mov_r64_m64_effect_exact_data 0x204faa 0x48 (by decide) 7 (.base 5 (.d8 0xb8)) (by decide) (by decide) (by decide))
      ⟨h.pc,rd.limit,rd⟩ b204faa rfl rfl
    have z : Changed r k root 0x204fae 7 ((memLoad (stage r k).external ((AddrMode.base 5 (.d8 0xb8)).addr (stage r k) 0x204fae) 64)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [Backed.load (n := 64) rd,stage_ram,addr,u.load 64 g])

def i204fae : Site where
  pc := 0x204fae
  step := fun s => s.set 0x204fb2 2 ((memLoad s.ram (s.g 5 + 0xffffffffffffffc0) 64))
  guard := fun s _ => Readable s (s.g 5 + 0xffffffffffffffc0) 8
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 5 (.d8 0xc0)).addr (stage r k) 0x204fb2 = s.g 5 + 0xffffffffffffffc0 := by
      change reg (stage r k) 5 + 0xffffffffffffffc0 = _
      exact (by rw [u.regs])
    have rd := (u.backed g).busData
    rw [←addr] at rd
    obtain ⟨t,edge,e⟩ := plain h 0x204fb2
      (mov_r64_m64_effect_step_data 0x204fae 0x48 (by decide) 2 (.base 5 (.d8 0xc0)) (by decide) (by decide) (by decide))
      (mov_r64_m64_effect_exact_data 0x204fae 0x48 (by decide) 2 (.base 5 (.d8 0xc0)) (by decide) (by decide) (by decide))
      ⟨h.pc,rd.limit,rd⟩ b204fae rfl rfl
    have z : Changed r k root 0x204fb2 2 ((memLoad (stage r k).external ((AddrMode.base 5 (.d8 0xc0)).addr (stage r k) 0x204fb2) 64)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [Backed.load (n := 64) rd,stage_ram,addr,u.load 64 g])

def i204fb2 : Site where
  pc := 0x204fb2
  step := fun s => s.set 0x204fb9 0 ((0xffffffffffffffea#64))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204fb9
      (mov_r64_imm32_effect_step 0x204fb2 0x48 0xc0 (by decide) (by decide) (by decide) 0xffffffea)
      (mov_r64_imm32_effect_exact 0x204fb2 0x48 0xc0 (by decide) (by decide) (by decide) 0xffffffea)
      h.pc b204fb2 rfl rfl
    have z : Changed r k root 0x204fb9 0 ((0xffffffffffffffea#64)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl)
    exact u.change z (rfl)

def i204fb9 : Site where
  pc := 0x204fb9
  step := fun s => (s.go 0x204fbc).signal 4 (((((s.g 3).setWidth 8) &&& (0x1#8)) == 0))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204fbc
      (test_r8_imm8_low_effect_step 0x204fb9 0xc3 0x1 (by decide) (by decide) (by decide))
      (test_r8_imm8_low_effect_exact 0x204fb9 0xc3 0x1 (by decide) (by decide) (by decide))
      h.pc b204fb9 rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    have f : (flags t).ZF = ((((reg (stage r k) 3).setWidth 8) &&& (0x1#8)) == 0) := e.flags.2.2.2.1
    refine signal (u.keep z) ?_
    rw [cc,(Fetched.result edge o).next o]
    change (flags t).ZF = _
    rw [f]
    exact (by rw [u.regs])

def i204fbc : Site where
  pc := 0x204fbc
  step := fun s => s.go (if (!s.bit) then 0x204fc9 else 0x204fbe)
  guard := fun s _ => s.test = 4
  sound := by
    intro r k root P s o h map u g
    exact u.keep (cond8 o h 5 0xb (!s.bit) (u.ne g) b204fbc (by decide))

def i204fbe : Site where
  pc := 0x204fbe
  step := fun s => s.go 0x205000
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    exact u.keep (jump8 o h 0x40 b204fbe (by decide))

def i204fc0 : Site where
  pc := 0x204fc0
  step := fun s => s.write 0x204fc4 (s.g 5 + 0xffffffffffffffc8) (s.g 14)
  guard := fun s P => WritableBytes s (s.g 5 + 0xffffffffffffffc8) 8 P
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 5 (.d8 0xc8)).addr (stage r k) 0x204fc4 = s.g 5 + 0xffffffffffffffc8 := by
      change reg (stage r k) 5 + 0xffffffffffffffc8 = _
      exact (by rw [u.regs])
    have wr := u.writeOk g
    rw [←stage_ram,←addr] at wr
    obtain ⟨t,st⟩ := store h 0x204fc4 (reg (stage r k) 14) wr
      (mov_m64_r64_effect_step_data 0x204fc0 0x4c (by decide) 6 (.base 5 (.d8 0xc8)) (by decide) (by decide) (by decide))
      (mov_m64_r64_effect_exact_data 0x204fc0 0x4c (by decide) 6 (.base 5 (.d8 0xc8)) (by decide) (by decide) (by decide))
      ⟨h.pc,wr.valid root⟩ b204fc0 (by exact Lift.applyWrites_mem_external _ _ _) rfl
      (by intro j; simp [movM64R64Effect])
    rw [addr] at st
    exact u.store g o h.covered st (by rw [u.regs])

def i204fc4 : Site where
  pc := 0x204fc4
  step := fun s => (s.go 0x204fc7).signal 4 (((((s.g 3).setWidth 8) &&& (0x1#8)) == 0))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204fc7
      (test_r8_imm8_low_effect_step 0x204fc4 0xc3 0x1 (by decide) (by decide) (by decide))
      (test_r8_imm8_low_effect_exact 0x204fc4 0xc3 0x1 (by decide) (by decide) (by decide))
      h.pc b204fc4 rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    have f : (flags t).ZF = ((((reg (stage r k) 3).setWidth 8) &&& (0x1#8)) == 0) := e.flags.2.2.2.1
    refine signal (u.keep z) ?_
    rw [cc,(Fetched.result edge o).next o]
    change (flags t).ZF = _
    rw [f]
    exact (by rw [u.regs])

def i204fc7 : Site where
  pc := 0x204fc7
  step := fun s => s.go (if s.bit then 0x205000 else 0x204fc9)
  guard := fun s _ => s.test = 4
  sound := by
    intro r k root P s o h map u g
    exact u.keep (cond8 o h 4 0x37 s.bit (u.cond g (by decide)) b204fc7 (by decide))

def i204fc9 : Site where
  pc := 0x204fc9
  step := fun s => s.set 0x204fcf 13 (((0x100#32)).setWidth 64)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204fcf
      (mov_r32_imm32_rex_effect_step 0x204fc9 0x41 0xbd (by decide) (by unfold MovImmOpcode; decide) 0x100)
      (mov_r32_imm32_rex_effect_exact 0x204fc9 0x41 0xbd (by decide) (by unfold MovImmOpcode; decide) 0x100)
      h.pc b204fc9 rfl rfl
    have z : Changed r k root 0x204fcf 13 (((0x100#32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 13,.rip]; simp; exact ne) rfl)
    exact u.change z (rfl)

def i204fcf : Site where
  pc := 0x204fcf
  step := fun s => s.set 0x204fd3 13 ((s.g 13) - (memLoad s.ram (s.g 5 + 0xffffffffffffffc8) 64))
  guard := fun s _ => Readable s (s.g 5 + 0xffffffffffffffc8) 8
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 5 (.d8 0xc8)).addr (stage r k) 0x204fd3 = s.g 5 + 0xffffffffffffffc8 := by
      change reg (stage r k) 5 + 0xffffffffffffffc8 = _
      exact (by rw [u.regs])
    have rd := (u.backed g).busData
    rw [←addr] at rd
    obtain ⟨t,edge,e⟩ := plain h 0x204fd3
      (sub_r64_m64_effect_step_data 0x204fcf 0x4c (by decide) 5 (.base 5 (.d8 0xc8)) (by decide) (by decide) (by decide))
      (sub_r64_m64_effect_exact_data 0x204fcf 0x4c (by decide) 5 (.base 5 (.d8 0xc8)) (by decide) (by decide) (by decide))
      ⟨h.pc,rd.limit,rd⟩ b204fcf rfl rfl
    have z : Changed r k root 0x204fd3 13 ((reg (stage r k) 13) - (memLoad (stage r k).external ((AddrMode.base 5 (.d8 0xc8)).addr (stage r k) 0x204fd3) 64)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 13,.flags,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [Backed.load (n := 64) rd,stage_ram,addr,u.load 64 g,u.regs])

def i204fd3 : Site where
  pc := 0x204fd3
  step := fun s => s.set 0x204fda 0 ((0xffffffffffffffea#64))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204fda
      (mov_r64_imm32_effect_step 0x204fd3 0x48 0xc0 (by decide) (by decide) (by decide) 0xffffffea)
      (mov_r64_imm32_effect_exact 0x204fd3 0x48 0xc0 (by decide) (by decide) (by decide) 0xffffffea)
      h.pc b204fd3 rfl rfl
    have z : Changed r k root 0x204fda 0 ((0xffffffffffffffea#64)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl)
    exact u.change z (rfl)

def i204fda : Site where
  pc := 0x204fda
  step := fun s => (s.go 0x204fdd).signal 7 (condHolds 7 (cmpSpec (s.g 13) (s.g 2)))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204fdd
      (cmp_r64_r64_effect_step 0x204fda 0x49 0xd5 (by decide) (by decide))
      (cmp_r64_r64_effect_exact 0x204fda 0x49 0xd5 (by decide) (by decide))
      h.pc b204fda rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    have f : flags t = cmpSpec (reg (stage r k) 13) (reg (stage r k) 2) := exactFlags e.flags
    refine signal (u.keep z) ?_
    rw [cc,(Fetched.result edge o).next o]
    change condHolds 7 (flags t) = _
    rw [f]
    exact (by rw [u.regs,u.regs])

def i204fdd : Site where
  pc := 0x204fdd
  step := fun s => s.go (if s.bit then 0x205000 else 0x204fdf)
  guard := fun s _ => s.test = 7
  sound := by
    intro r k root P s o h map u g
    exact u.keep (cond8 o h 7 0x21 s.bit (u.cond g (by decide)) b204fdd (by decide))

def i204fdf : Site where
  pc := 0x204fdf
  step := fun s => s.set 0x204fe3 0 ((memLoad s.ram (s.g 5 + 0xffffffffffffffc8) 64))
  guard := fun s _ => Readable s (s.g 5 + 0xffffffffffffffc8) 8
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 5 (.d8 0xc8)).addr (stage r k) 0x204fe3 = s.g 5 + 0xffffffffffffffc8 := by
      change reg (stage r k) 5 + 0xffffffffffffffc8 = _
      exact (by rw [u.regs])
    have rd := (u.backed g).busData
    rw [←addr] at rd
    obtain ⟨t,edge,e⟩ := plain h 0x204fe3
      (mov_r64_m64_effect_step_data 0x204fdf 0x48 (by decide) 0 (.base 5 (.d8 0xc8)) (by decide) (by decide) (by decide))
      (mov_r64_m64_effect_exact_data 0x204fdf 0x48 (by decide) 0 (.base 5 (.d8 0xc8)) (by decide) (by decide) (by decide))
      ⟨h.pc,rd.limit,rd⟩ b204fdf rfl rfl
    have z : Changed r k root 0x204fe3 0 ((memLoad (stage r k).external ((AddrMode.base 5 (.d8 0xc8)).addr (stage r k) 0x204fe3) 64)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [Backed.load (n := 64) rd,stage_ram,addr,u.load 64 g])

def i204fe3 : Site where
  pc := 0x204fe3
  step := fun s => s.set 0x204fea 2 ((s.g 0 + 0x629300))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204fea
      (lea_r64_effect_step 0x204fe3 0x48 (by decide) 2 (.base 0 (.d32 0x629300)) (by decide) (by decide) (by decide))
      (lea_r64_effect_exact 0x204fe3 0x48 (by decide) 2 (.base 0 (.d32 0x629300)) (by decide) (by decide) (by decide))
      h.pc b204fe3 rfl rfl
    have z : Changed r k root 0x204fea 2 ((reg (stage r k) 0 + 0x629300)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i204fea : Site where
  pc := 0x204fea
  step := fun s => s.set 0x204fed 1 ((s.g 13))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204fed
      (mov_r64_r64_effect_step 0x204fea 0x4c 0xe9 (by decide) (by decide))
      (mov_r64_r64_effect_exact 0x204fea 0x4c 0xe9 (by decide) (by decide))
      h.pc b204fea rfl rfl
    have z : Changed r k root 0x204fed 1 ((reg (stage r k) 13)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i204ff2 : Site where
  pc := 0x204ff2
  step := fun s => (s.go 0x204ff5).signal 4 ((((s.g 0) &&& (s.g 0)) == 0))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204ff5
      (test_r64_r64_effect_step 0x204ff2 0x48 0xc0 (by decide) (by decide))
      (test_r64_r64_effect_exact 0x204ff2 0x48 0xc0 (by decide) (by decide))
      h.pc b204ff2 rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    have f : (flags t).ZF = (((reg (stage r k) 0) &&& (reg (stage r k) 0)) == 0) := e.flags.2.2.2.1
    refine signal (u.keep z) ?_
    rw [cc,(Fetched.result edge o).next o]
    change (flags t).ZF = _
    rw [f]
    exact (by rw [u.regs])

def i204ff5 : Site where
  pc := 0x204ff5
  step := fun s => (s.set 0x204ffc 0 ((0xfffffffffffffff2#64))).signal s.test s.bit
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204ffc
      (mov_r64_imm32_effect_step 0x204ff5 0x48 0xc0 (by decide) (by decide) (by decide) 0xfffffff2)
      (mov_r64_imm32_effect_exact 0x204ff5 0x48 0xc0 (by decide) (by decide) (by decide) 0xfffffff2)
      h.pc b204ff5 rfl rfl
    have z : Changed r k root 0x204ffc 0 ((0xfffffffffffffff2#64)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl)
    refine carry u (u.change z (rfl)) ?_
    rw [(Fetched.result edge o).next o]
    exact e.agrees.agree .flags (by simp) rfl

def i204ffc : Site where
  pc := 0x204ffc
  step := fun s => s.set 0x205000 0 (if s.bit then (s.g 13) else (s.g 0))
  guard := fun s _ => s.test = 4
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x205000
      (cmov_r64_r64_effect_step 0x204ffc 4 0x49 (by decide) 0xc5 (by decide) s.bit)
      (cmov_r64_r64_effect_exact 0x204ffc 4 0x49 (by decide) 0xc5 (by decide) s.bit)
      ⟨h.pc,(u.cond g (by decide))⟩ b204ffc rfl rfl
    have z : Changed r k root 0x205000 0 (if s.bit then (reg (stage r k) 13) else (reg (stage r k) 0)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs,u.regs])

def i205000 : Site where
  pc := 0x205000
  step := fun s => s.set 0x205004 4 ((s.g 4) + (0x38#64))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x205004
      (add_r64_imm8_effect_step 0x205000 0x48 0xc4 0x38 (by decide) (by decide) (by decide))
      (add_r64_imm8_effect_exact 0x205000 0x48 0xc4 0x38 (by decide) (by decide) (by decide))
      h.pc b205000 rfl rfl
    have z : Changed r k root 0x205004 4 ((reg (stage r k) 4) + (0x38#64)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 4,.flags,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i205004 : Site where
  pc := 0x205004
  step := fun s => s.pop 0x205005 3
  guard := fun s _ => Cell s.ram (s.g 4)
  sound := by
    intro r k root P s o h map u g
    exact u.pop (Low.pop o h (u.regs 4) (u.top g) 0x5b (by unfold PopOpcode; decide) (by decide) b205004)

def i205005 : Site where
  pc := 0x205005
  step := fun s => s.pop 0x205007 12
  guard := fun s _ => Cell s.ram (s.g 4)
  sound := by
    intro r k root P s o h map u g
    exact u.pop (Low.popHi o h (u.regs 4) (u.top g) 0x5c (by unfold PopOpcode; decide) (by decide) b205005)

def i205007 : Site where
  pc := 0x205007
  step := fun s => s.pop 0x205009 13
  guard := fun s _ => Cell s.ram (s.g 4)
  sound := by
    intro r k root P s o h map u g
    exact u.pop (Low.popHi o h (u.regs 4) (u.top g) 0x5d (by unfold PopOpcode; decide) (by decide) b205007)

def i205009 : Site where
  pc := 0x205009
  step := fun s => s.pop 0x20500b 14
  guard := fun s _ => Cell s.ram (s.g 4)
  sound := by
    intro r k root P s o h map u g
    exact u.pop (Low.popHi o h (u.regs 4) (u.top g) 0x5e (by unfold PopOpcode; decide) (by decide) b205009)

def i20500b : Site where
  pc := 0x20500b
  step := fun s => s.pop 0x20500d 15
  guard := fun s _ => Cell s.ram (s.g 4)
  sound := by
    intro r k root P s o h map u g
    exact u.pop (Low.popHi o h (u.regs 4) (u.top g) 0x5f (by unfold PopOpcode; decide) (by decide) b20500b)

def i20500d : Site where
  pc := 0x20500d
  step := fun s => s.pop 0x20500e 5
  guard := fun s _ => Cell s.ram (s.g 4)
  sound := by
    intro r k root P s o h map u g
    exact u.pop (Low.pop o h (u.regs 4) (u.top g) 0x5d (by unfold PopOpcode; decide) (by decide) b20500d)

def i20500e : Site where
  pc := 0x20500e
  step := fun s => s.set (memLoad s.ram (s.g 4) 64) 4 (s.g 4 + 8)
  guard := fun s _ => Cell s.ram (s.g 4) ∧ (memLoad s.ram (s.g 4) 64).toNat < 2^32
  sound := by
    intro r k root P s o h map u g
    exact u.change (leave o h (u.regs 4) (u.top g.1) g.2 b20500e) rfl

def i2045f0 : Site where
  pc := 0x2045f0
  step := fun s => (s.go 0x2045f7).signal 4 (condHolds 4 (cmpSpec (memLoad s.ram (s.g 7 + 0x2c4) 32) (0x0#32)))
  guard := fun s _ => Readable s (s.g 7 + 0x2c4) 4
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 7 (.d32 0x2c4)).addr (stage r k) 0x2045f7 = s.g 7 + 0x2c4 := by
      change reg (stage r k) 7 + 0x2c4 = _
      exact (by rw [u.regs])
    have rd := (u.backed g).busData
    rw [←addr] at rd
    obtain ⟨t,edge,e⟩ := plain h 0x2045f7
      (cmp_m32_imm8_effect_step_data 0x2045f0 (.base 7 (.d32 0x2c4)) (by decide) (by decide) (by decide) 0x0)
      (cmp_m32_imm8_effect_exact_data 0x2045f0 (.base 7 (.d32 0x2c4)) (by decide) (by decide) (by decide) 0x0)
      ⟨h.pc,rd.limit,rd⟩ b2045f0 rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    have f : flags t = cmpSpec (memLoad (stage r k).external ((AddrMode.base 7 (.d32 0x2c4)).addr (stage r k) 0x2045f7) 32) (0x0#32) := exactFlags e.flags
    refine signal (u.keep z) ?_
    rw [cc,(Fetched.result edge o).next o]
    change condHolds 4 (flags t) = _
    rw [f]
    exact (by rw [Backed.load (n := 32) rd,stage_ram,addr,u.load 32 g])

def i2045f7 : Site where
  pc := 0x2045f7
  step := fun s => s.go (if s.bit then 0x20463c else 0x2045f9)
  guard := fun s _ => s.test = 4
  sound := by
    intro r k root P s o h map u g
    exact u.keep (cond8 o h 4 0x43 s.bit (u.cond g (by decide)) b2045f7 (by decide))

def i2045f9 : Site where
  pc := 0x2045f9
  step := fun s => s.push 0x2045fa (s.g 5)
  guard := fun s P => StackSlot s P
  sound := by
    intro r k root P s o h map u g
    exact u.push g (Low.push o h (by rw [u.regs]) (u.cell g.cell) 0x55 (by unfold PushOpcode; decide) b2045f9) (u.regs _)

def i2045fa : Site where
  pc := 0x2045fa
  step := fun s => s.set 0x2045fd 5 ((s.g 4))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x2045fd
      (mov_r64_r64_effect_step 0x2045fa 0x48 0xe5 (by decide) (by decide))
      (mov_r64_r64_effect_exact 0x2045fa 0x48 0xe5 (by decide) (by decide))
      h.pc b2045fa rfl rfl
    have z : Changed r k root 0x2045fd 5 ((reg (stage r k) 4)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 5,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i2045fd : Site where
  pc := 0x2045fd
  step := fun s => s.push 0x2045ff (s.g 15)
  guard := fun s P => StackSlot s P
  sound := by
    intro r k root P s o h map u g
    exact u.push g (Low.pushHi o h (by rw [u.regs]) (u.cell g.cell) 0x57 (by unfold PushOpcode; decide) b2045fd) (u.regs _)

def i2045ff : Site where
  pc := 0x2045ff
  step := fun s => s.push 0x204601 (s.g 14)
  guard := fun s P => StackSlot s P
  sound := by
    intro r k root P s o h map u g
    exact u.push g (Low.pushHi o h (by rw [u.regs]) (u.cell g.cell) 0x56 (by unfold PushOpcode; decide) b2045ff) (u.regs _)

def i204601 : Site where
  pc := 0x204601
  step := fun s => s.push 0x204603 (s.g 13)
  guard := fun s P => StackSlot s P
  sound := by
    intro r k root P s o h map u g
    exact u.push g (Low.pushHi o h (by rw [u.regs]) (u.cell g.cell) 0x55 (by unfold PushOpcode; decide) b204601) (u.regs _)

def i204603 : Site where
  pc := 0x204603
  step := fun s => s.push 0x204605 (s.g 12)
  guard := fun s P => StackSlot s P
  sound := by
    intro r k root P s o h map u g
    exact u.push g (Low.pushHi o h (by rw [u.regs]) (u.cell g.cell) 0x54 (by unfold PushOpcode; decide) b204603) (u.regs _)

def i204605 : Site where
  pc := 0x204605
  step := fun s => s.push 0x204606 (s.g 3)
  guard := fun s P => StackSlot s P
  sound := by
    intro r k root P s o h map u g
    exact u.push g (Low.push o h (by rw [u.regs]) (u.cell g.cell) 0x53 (by unfold PushOpcode; decide) b204605) (u.regs _)

def i204606 : Site where
  pc := 0x204606
  step := fun s => s.set 0x20460a 4 ((s.g 4) - (0x28#64))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x20460a
      (sub_r64_imm8_effect_step 0x204606 0x48 0xec 0x28 (by decide) (by decide) (by decide))
      (sub_r64_imm8_effect_exact 0x204606 0x48 0xec 0x28 (by decide) (by decide) (by decide))
      h.pc b204606 rfl rfl
    have z : Changed r k root 0x20460a 4 ((reg (stage r k) 4) - (0x28#64)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 4,.flags,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i20460a : Site where
  pc := 0x20460a
  step := fun s => s.set 0x20460d 14 ((s.g 2))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x20460d
      (mov_r64_r64_effect_step 0x20460a 0x49 0xd6 (by decide) (by decide))
      (mov_r64_r64_effect_exact 0x20460a 0x49 0xd6 (by decide) (by decide))
      h.pc b20460a rfl rfl
    have z : Changed r k root 0x20460d 14 ((reg (stage r k) 2)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 14,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i20460d : Site where
  pc := 0x20460d
  step := fun s => s.set 0x204611 1 ((s.g 5 + 0xffffffffffffffcc))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204611
      (lea_r64_effect_step 0x20460d 0x48 (by decide) 1 (.base 5 (.d8 0xcc)) (by decide) (by decide) (by decide))
      (lea_r64_effect_exact 0x20460d 0x48 (by decide) 1 (.base 5 (.d8 0xcc)) (by decide) (by decide) (by decide))
      h.pc b20460d rfl rfl
    have z : Changed r k root 0x204611 1 ((reg (stage r k) 5 + 0xffffffffffffffcc)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i204611 : Site where
  pc := 0x204611
  step := fun s => s.set 0x204615 8 ((s.g 5 + 0xffffffffffffffd0))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204615
      (lea_r64_effect_step 0x204611 0x4c (by decide) 0 (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide))
      (lea_r64_effect_exact 0x204611 0x4c (by decide) 0 (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide))
      h.pc b204611 rfl rfl
    have z : Changed r k root 0x204615 8 ((reg (stage r k) 5 + 0xffffffffffffffd0)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 8,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i204615 : Site where
  pc := 0x204615
  step := fun s => s.set 0x20461a 2 (((0x629300#32)).setWidth 64)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x20461a
      (mov_r32_imm32_effect_step 0x204615 0xba (by unfold MovImmOpcode; decide) 0x629300)
      (mov_r32_imm32_effect_exact 0x204615 0xba (by unfold MovImmOpcode; decide) 0x629300)
      h.pc b204615 rfl rfl
    have z : Changed r k root 0x20461a 2 (((0x629300#32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl)
    exact u.change z (rfl)

def i20461a : Site where
  pc := 0x20461a
  step := fun s => s.set 0x204620 9 (((0x629400#32)).setWidth 64)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204620
      (mov_r32_imm32_rex_effect_step 0x20461a 0x41 0xb9 (by decide) (by unfold MovImmOpcode; decide) 0x629400)
      (mov_r32_imm32_rex_effect_exact 0x20461a 0x41 0xb9 (by decide) (by unfold MovImmOpcode; decide) 0x629400)
      h.pc b20461a rfl rfl
    have z : Changed r k root 0x204620 9 (((0x629400#32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 9,.rip]; simp; exact ne) rfl)
    exact u.change z (rfl)

def i204620 : Site where
  pc := 0x204620
  step := fun s => s.set 0x204623 3 ((s.g 7))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204623
      (mov_r64_r64_effect_step 0x204620 0x48 0xfb (by decide) (by decide))
      (mov_r64_r64_effect_exact 0x204620 0x48 0xfb (by decide) (by decide))
      h.pc b204620 rfl rfl
    have z : Changed r k root 0x204623 3 ((reg (stage r k) 7)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 3,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i204623 : Site where
  pc := 0x204623
  step := fun s => s.push 0x203f10 0x204628
  guard := fun s P => StackSlot s P
  sound := by
    intro r k root P s o h map u g
    exact u.push g (call o h (by rw [u.regs]) (u.cell g.cell) 0xfffff8e8 b204623 (by decide)) rfl

def i204628 : Site where
  pc := 0x204628
  step := fun s => (s.go 0x20462b).signal 4 ((((s.g 0) &&& (s.g 0)) == 0))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x20462b
      (test_r64_r64_effect_step 0x204628 0x48 0xc0 (by decide) (by decide))
      (test_r64_r64_effect_exact 0x204628 0x48 0xc0 (by decide) (by decide))
      h.pc b204628 rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    have f : (flags t).ZF = (((reg (stage r k) 0) &&& (reg (stage r k) 0)) == 0) := e.flags.2.2.2.1
    refine signal (u.keep z) ?_
    rw [cc,(Fetched.result edge o).next o]
    change (flags t).ZF = _
    rw [f]
    exact (by rw [u.regs])

def i20462b : Site where
  pc := 0x20462b
  step := fun s => s.go (if s.bit then 0x204644 else 0x20462d)
  guard := fun s _ => s.test = 4
  sound := by
    intro r k root P s o h map u g
    exact u.keep (cond8 o h 4 0x17 s.bit (u.cond g (by decide)) b20462b (by decide))

def i20462d : Site where
  pc := 0x20462d
  step := fun s => s.set 0x204631 4 ((s.g 4) + (0x28#64))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204631
      (add_r64_imm8_effect_step 0x20462d 0x48 0xc4 0x28 (by decide) (by decide) (by decide))
      (add_r64_imm8_effect_exact 0x20462d 0x48 0xc4 0x28 (by decide) (by decide) (by decide))
      h.pc b20462d rfl rfl
    have z : Changed r k root 0x204631 4 ((reg (stage r k) 4) + (0x28#64)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 4,.flags,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i204631 : Site where
  pc := 0x204631
  step := fun s => s.pop 0x204632 3
  guard := fun s _ => Cell s.ram (s.g 4)
  sound := by
    intro r k root P s o h map u g
    exact u.pop (Low.pop o h (u.regs 4) (u.top g) 0x5b (by unfold PopOpcode; decide) (by decide) b204631)

def i204632 : Site where
  pc := 0x204632
  step := fun s => s.pop 0x204634 12
  guard := fun s _ => Cell s.ram (s.g 4)
  sound := by
    intro r k root P s o h map u g
    exact u.pop (Low.popHi o h (u.regs 4) (u.top g) 0x5c (by unfold PopOpcode; decide) (by decide) b204632)

def i204634 : Site where
  pc := 0x204634
  step := fun s => s.pop 0x204636 13
  guard := fun s _ => Cell s.ram (s.g 4)
  sound := by
    intro r k root P s o h map u g
    exact u.pop (Low.popHi o h (u.regs 4) (u.top g) 0x5d (by unfold PopOpcode; decide) (by decide) b204634)

def i204636 : Site where
  pc := 0x204636
  step := fun s => s.pop 0x204638 14
  guard := fun s _ => Cell s.ram (s.g 4)
  sound := by
    intro r k root P s o h map u g
    exact u.pop (Low.popHi o h (u.regs 4) (u.top g) 0x5e (by unfold PopOpcode; decide) (by decide) b204636)

def i204638 : Site where
  pc := 0x204638
  step := fun s => s.pop 0x20463a 15
  guard := fun s _ => Cell s.ram (s.g 4)
  sound := by
    intro r k root P s o h map u g
    exact u.pop (Low.popHi o h (u.regs 4) (u.top g) 0x5f (by unfold PopOpcode; decide) (by decide) b204638)

def i20463a : Site where
  pc := 0x20463a
  step := fun s => s.pop 0x20463b 5
  guard := fun s _ => Cell s.ram (s.g 4)
  sound := by
    intro r k root P s o h map u g
    exact u.pop (Low.pop o h (u.regs 4) (u.top g) 0x5d (by unfold PopOpcode; decide) (by decide) b20463a)

def i20463b : Site where
  pc := 0x20463b
  step := fun s => s.set (memLoad s.ram (s.g 4) 64) 4 (s.g 4 + 8)
  guard := fun s _ => Cell s.ram (s.g 4) ∧ (memLoad s.ram (s.g 4) 64).toNat < 2^32
  sound := by
    intro r k root P s o h map u g
    exact u.change (leave o h (u.regs 4) (u.top g.1) g.2 b20463b) rfl

def i204644 : Site where
  pc := 0x204644
  step := fun s => (s.go 0x204648).signal 4 (condHolds 4 (cmpSpec (memLoad s.ram (s.g 5 + 0xffffffffffffffd0) 32) (0xffffffff#32)))
  guard := fun s _ => Readable s (s.g 5 + 0xffffffffffffffd0) 4
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 5 (.d8 0xd0)).addr (stage r k) 0x204648 = s.g 5 + 0xffffffffffffffd0 := by
      change reg (stage r k) 5 + 0xffffffffffffffd0 = _
      exact (by rw [u.regs])
    have rd := (u.backed g).busData
    rw [←addr] at rd
    obtain ⟨t,edge,e⟩ := plain h 0x204648
      (cmp_m32_imm8_effect_step_data 0x204644 (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide) 0xff)
      (cmp_m32_imm8_effect_exact_data 0x204644 (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide) 0xff)
      ⟨h.pc,rd.limit,rd⟩ b204644 rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    have f : flags t = cmpSpec (memLoad (stage r k).external ((AddrMode.base 5 (.d8 0xd0)).addr (stage r k) 0x204648) 32) (0xffffffff#32) := exactFlags e.flags
    refine signal (u.keep z) ?_
    rw [cc,(Fetched.result edge o).next o]
    change condHolds 4 (flags t) = _
    rw [f]
    exact (by rw [Backed.load (n := 32) rd,stage_ram,addr,u.load 32 g])

def i204648 : Site where
  pc := 0x204648
  step := fun s => (s.set 0x20464f 0 ((0xffffffffffffffef#64))).signal s.test s.bit
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x20464f
      (mov_r64_imm32_effect_step 0x204648 0x48 0xc0 (by decide) (by decide) (by decide) 0xffffffef)
      (mov_r64_imm32_effect_exact 0x204648 0x48 0xc0 (by decide) (by decide) (by decide) 0xffffffef)
      h.pc b204648 rfl rfl
    have z : Changed r k root 0x20464f 0 ((0xffffffffffffffef#64)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl)
    refine carry u (u.change z (rfl)) ?_
    rw [(Fetched.result edge o).next o]
    exact e.agrees.agree .flags (by simp) rfl

def i20464f : Site where
  pc := 0x20464f
  step := fun s => s.go (if (!s.bit) then 0x20462d else 0x204651)
  guard := fun s _ => s.test = 4
  sound := by
    intro r k root P s o h map u g
    exact u.keep (cond8 o h 5 0xdc (!s.bit) (u.ne g) b20464f (by decide))

def i204651 : Site where
  pc := 0x204651
  step := fun s => (s.go 0x204658).signal 4 (condHolds 4 (cmpSpec (memLoad s.ram (0x629400) 8) (0x0#8)))
  guard := fun s _ => Readable s (0x629400) 1
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.rip 0x424da8).addr (stage r k) 0x204658 = 0x629400 := by
      change 0x629400 = _
      exact rfl
    have rd := (u.backed g).busData
    rw [←addr] at rd
    obtain ⟨t,edge,e⟩ := plain h 0x204658
      (cmp_m8_imm8_effect_step_data 0x204651 (.rip 0x424da8) (by decide) (by decide) (by decide) 0x0)
      (cmp_m8_imm8_effect_exact_data 0x204651 (.rip 0x424da8) (by decide) (by decide) (by decide) 0x0)
      ⟨h.pc,rd.limit,rd⟩ b204651 rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    have f : flags t = cmpSpec (memLoad (stage r k).external ((AddrMode.rip 0x424da8).addr (stage r k) 0x204658) 8) (0x0#8) := exactFlags e.flags
    refine signal (u.keep z) ?_
    rw [cc,(Fetched.result edge o).next o]
    change condHolds 4 (flags t) = _
    rw [f]
    exact (by rw [Backed.load (n := 8) rd,stage_ram,addr,u.load 8 g])

def i204658 : Site where
  pc := 0x204658
  step := fun s => s.go (if s.bit then 0x20462d else 0x20465a)
  guard := fun s _ => s.test = 4
  sound := by
    intro r k root P s o h map u g
    exact u.keep (cond8 o h 4 0xd3 s.bit (u.cond g (by decide)) b204658 (by decide))

def i20465a : Site where
  pc := 0x20465a
  step := fun s => s.set 0x20465d 0 (((memLoad s.ram (s.g 5 + 0xffffffffffffffcc) 32)).setWidth 64)
  guard := fun s _ => Readable s (s.g 5 + 0xffffffffffffffcc) 4
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 5 (.d8 0xcc)).addr (stage r k) 0x20465d = s.g 5 + 0xffffffffffffffcc := by
      change reg (stage r k) 5 + 0xffffffffffffffcc = _
      exact (by rw [u.regs])
    have rd := (u.backed g).busData
    rw [←addr] at rd
    obtain ⟨t,edge,e⟩ := plain h 0x20465d
      (mov_r32_m32_low_effect_step_data 0x20465a 0 (.base 5 (.d8 0xcc)) (by decide) (by decide) (by decide))
      (mov_r32_m32_low_effect_exact_data 0x20465a 0 (.base 5 (.d8 0xcc)) (by decide) (by decide) (by decide))
      ⟨h.pc,rd.limit,rd⟩ b20465a rfl rfl
    have z : Changed r k root 0x20465d 0 (((memLoad (stage r k).external ((AddrMode.base 5 (.d8 0xcc)).addr (stage r k) 0x20465d) 32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [Backed.load (n := 32) rd,stage_ram,addr,u.load 32 g])

def i20465d : Site where
  pc := 0x20465d
  step := fun s => s.write 0x204661 (s.g 5 + 0xffffffffffffffb8) (s.g 0)
  guard := fun s P => WritableBytes s (s.g 5 + 0xffffffffffffffb8) 8 P
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 5 (.d8 0xb8)).addr (stage r k) 0x204661 = s.g 5 + 0xffffffffffffffb8 := by
      change reg (stage r k) 5 + 0xffffffffffffffb8 = _
      exact (by rw [u.regs])
    have wr := u.writeOk g
    rw [←stage_ram,←addr] at wr
    obtain ⟨t,st⟩ := store h 0x204661 (reg (stage r k) 0) wr
      (mov_m64_r64_effect_step_data 0x20465d 0x48 (by decide) 0 (.base 5 (.d8 0xb8)) (by decide) (by decide) (by decide))
      (mov_m64_r64_effect_exact_data 0x20465d 0x48 (by decide) 0 (.base 5 (.d8 0xb8)) (by decide) (by decide) (by decide))
      ⟨h.pc,wr.valid root⟩ b20465d (by exact Lift.applyWrites_mem_external _ _ _) rfl
      (by intro j; simp [movM64R64Effect])
    rw [addr] at st
    exact u.store g o h.covered st (by rw [u.regs])

def i204661 : Site where
  pc := 0x204661
  step := fun s => s.set 0x204668 0 (BitVec.ofInt 64 ((s.g 0).toInt * (0x2068#64).toInt))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204668
      (imul_r64_r64_imm32_effect_step 0x204661 0x48 (by decide) 0xc0 (by decide) 0x2068)
      (imul_r64_r64_imm32_effect_exact 0x204661 0x48 (by decide) 0xc0 (by decide) 0x2068)
      h.pc b204661 rfl rfl
    have z : Changed r k root 0x204668 0 (BitVec.ofInt 64 ((reg (stage r k) 0).toInt * (0x2068#64).toInt)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i204668 : Site where
  pc := 0x204668
  step := fun s => (s.go 0x20466f).signal 4 (condHolds 4 (cmpSpec (memLoad s.ram (s.g 0 + 0x222afc) 32) (0x0#32)))
  guard := fun s _ => Readable s (s.g 0 + 0x222afc) 4
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 0 (.d32 0x222afc)).addr (stage r k) 0x20466f = s.g 0 + 0x222afc := by
      change reg (stage r k) 0 + 0x222afc = _
      exact (by rw [u.regs])
    have rd := (u.backed g).busData
    rw [←addr] at rd
    obtain ⟨t,edge,e⟩ := plain h 0x20466f
      (cmp_m32_imm8_effect_step_data 0x204668 (.base 0 (.d32 0x222afc)) (by decide) (by decide) (by decide) 0x0)
      (cmp_m32_imm8_effect_exact_data 0x204668 (.base 0 (.d32 0x222afc)) (by decide) (by decide) (by decide) 0x0)
      ⟨h.pc,rd.limit,rd⟩ b204668 rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    have f : flags t = cmpSpec (memLoad (stage r k).external ((AddrMode.base 0 (.d32 0x222afc)).addr (stage r k) 0x20466f) 32) (0x0#32) := exactFlags e.flags
    refine signal (u.keep z) ?_
    rw [cc,(Fetched.result edge o).next o]
    change condHolds 4 (flags t) = _
    rw [f]
    exact (by rw [Backed.load (n := 32) rd,stage_ram,addr,u.load 32 g])

def i20466f : Site where
  pc := 0x20466f
  step := fun s => s.go (if s.bit then 0x20479f else 0x204675)
  guard := fun s _ => s.test = 4
  sound := by
    intro r k root P s o h map u g
    exact u.keep (cond32 o h 4 0x12a s.bit (u.cond g (by decide)) b20466f (by decide))

def i204675 : Site where
  pc := 0x204675
  step := fun s => s.set 0x20467b 6 (((memLoad s.ram (s.g 3 + 0x2bc) 32)).setWidth 64)
  guard := fun s _ => Readable s (s.g 3 + 0x2bc) 4
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 3 (.d32 0x2bc)).addr (stage r k) 0x20467b = s.g 3 + 0x2bc := by
      change reg (stage r k) 3 + 0x2bc = _
      exact (by rw [u.regs])
    have rd := (u.backed g).busData
    rw [←addr] at rd
    obtain ⟨t,edge,e⟩ := plain h 0x20467b
      (mov_r32_m32_low_effect_step_data 0x204675 6 (.base 3 (.d32 0x2bc)) (by decide) (by decide) (by decide))
      (mov_r32_m32_low_effect_exact_data 0x204675 6 (.base 3 (.d32 0x2bc)) (by decide) (by decide) (by decide))
      ⟨h.pc,rd.limit,rd⟩ b204675 rfl rfl
    have z : Changed r k root 0x20467b 6 (((memLoad (stage r k).external ((AddrMode.base 3 (.d32 0x2bc)).addr (stage r k) 0x20467b) 32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [Backed.load (n := 32) rd,stage_ram,addr,u.load 32 g])

def i20467b : Site where
  pc := 0x20467b
  step := fun s => s.set 0x204681 1 (((memLoad s.ram (s.g 0 + 0x222af0) 32)).setWidth 64)
  guard := fun s _ => Readable s (s.g 0 + 0x222af0) 4
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 0 (.d32 0x222af0)).addr (stage r k) 0x204681 = s.g 0 + 0x222af0 := by
      change reg (stage r k) 0 + 0x222af0 = _
      exact (by rw [u.regs])
    have rd := (u.backed g).busData
    rw [←addr] at rd
    obtain ⟨t,edge,e⟩ := plain h 0x204681
      (mov_r32_m32_low_effect_step_data 0x20467b 1 (.base 0 (.d32 0x222af0)) (by decide) (by decide) (by decide))
      (mov_r32_m32_low_effect_exact_data 0x20467b 1 (.base 0 (.d32 0x222af0)) (by decide) (by decide) (by decide))
      ⟨h.pc,rd.limit,rd⟩ b20467b rfl rfl
    have z : Changed r k root 0x204681 1 (((memLoad (stage r k).external ((AddrMode.base 0 (.d32 0x222af0)).addr (stage r k) 0x204681) 32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [Backed.load (n := 32) rd,stage_ram,addr,u.load 32 g])

def i204681 : Site where
  pc := 0x204681
  step := fun s => s.set 0x204683 2 ((((s.g 1).setWidth 32)).setWidth 64)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204683
      (mov_r32_r32_effect_step 0x204681 0xca (by decide))
      (mov_r32_r32_effect_exact 0x204681 0xca (by decide))
      h.pc b204681 rfl rfl
    have z : Changed r k root 0x204683 2 ((((reg (stage r k) 1).setWidth 32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i204683 : Site where
  pc := 0x204683
  step := fun s => s.set 0x204686 2 ((((s.g 2).setWidth 32) >>> 6).setWidth 64)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204686
      (shr_r32_imm8_effect_step 0x204683 0xea 0x6 (by decide) (by decide))
      (shr_r32_imm8_effect_exact 0x204683 0xea 0x6 (by decide) (by decide))
      h.pc b204683 rfl rfl
    have z : Changed r k root 0x204686 2 ((((reg (stage r k) 2).setWidth 32) >>> 6).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 2,.flags,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i204686 : Site where
  pc := 0x204686
  step := fun s => s.write 0x204689 (s.g 5 + 0xffffffffffffffd4) ((s.g 6).setWidth 32)
  guard := fun s P => WritableBytes s (s.g 5 + 0xffffffffffffffd4) 4 P
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 5 (.d8 0xd4)).addr (stage r k) 0x204689 = s.g 5 + 0xffffffffffffffd4 := by
      change reg (stage r k) 5 + 0xffffffffffffffd4 = _
      exact (by rw [u.regs])
    have wr := u.writeOk g
    rw [←stage_ram,←addr] at wr
    obtain ⟨t,st⟩ := store h 0x204689 ((reg (stage r k) 6).setWidth 32) wr
      (mov_m32_r32_low_effect_step_data 0x204686 6 (.base 5 (.d8 0xd4)) (by decide) (by decide) (by decide))
      (mov_m32_r32_low_effect_exact_data 0x204686 6 (.base 5 (.d8 0xd4)) (by decide) (by decide) (by decide))
      ⟨h.pc,wr.valid root⟩ b204686 (by exact Lift.applyWrites_mem_external _ _ _) rfl
      (by intro j; simp [movM32R32LowEffect])
    rw [addr] at st
    exact u.store g o h.covered st (by rw [u.regs])

def i204689 : Site where
  pc := 0x204689
  step := fun s => (s.go 0x20468f).signal 4 (condHolds 4 (cmpSpec (memLoad s.ram (s.g 0 + 0x222af4) 32) ((s.g 6).setWidth 32)))
  guard := fun s _ => Readable s (s.g 0 + 0x222af4) 4
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 0 (.d32 0x222af4)).addr (stage r k) 0x20468f = s.g 0 + 0x222af4 := by
      change reg (stage r k) 0 + 0x222af4 = _
      exact (by rw [u.regs])
    have rd := (u.backed g).busData
    rw [←addr] at rd
    obtain ⟨t,edge,e⟩ := plain h 0x20468f
      (cmp_m32_r32_effect_step_data 0x204689 6 (.base 0 (.d32 0x222af4)) (by decide) (by decide) (by decide))
      (cmp_m32_r32_effect_exact_data 0x204689 6 (.base 0 (.d32 0x222af4)) (by decide) (by decide) (by decide))
      ⟨h.pc,rd.limit,rd⟩ b204689 rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    have f : flags t = cmpSpec (memLoad (stage r k).external ((AddrMode.base 0 (.d32 0x222af4)).addr (stage r k) 0x20468f) 32) ((reg (stage r k) 6).setWidth 32) := exactFlags e.flags
    refine signal (u.keep z) ?_
    rw [cc,(Fetched.result edge o).next o]
    change condHolds 4 (flags t) = _
    rw [f]
    exact (by rw [Backed.load (n := 32) rd,stage_ram,addr,u.load 32 g,u.regs])

def i20468f : Site where
  pc := 0x20468f
  step := fun s => s.set 0x204692 2 ((if (!s.bit) then ((s.g 1).setWidth 32) else ((s.g 2).setWidth 32)).setWidth 64)
  guard := fun s _ => s.test = 4
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204692
      (cmov_r32_r32_effect_step 0x20468f 5 0xd1 (by decide) (!s.bit))
      (cmov_r32_r32_effect_exact 0x20468f 5 0xd1 (by decide) (!s.bit))
      ⟨h.pc,(u.ne g)⟩ b20468f rfl rfl
    have z : Changed r k root 0x204692 2 ((if (!s.bit) then ((reg (stage r k) 1).setWidth 32) else ((reg (stage r k) 2).setWidth 32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs,u.regs])

def i204692 : Site where
  pc := 0x204692
  step := fun s => s.set 0x204694 2 ((~~~((s.g 2).setWidth 32)).setWidth 64)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204694
      (not_r32_effect_step 0x204692 0xd2 (by decide) (by decide))
      (not_r32_effect_exact 0x204692 0xd2 (by decide) (by decide))
      h.pc b204692 rfl rfl
    have z : Changed r k root 0x204694 2 ((~~~((reg (stage r k) 2).setWidth 32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i204694 : Site where
  pc := 0x204694
  step := fun s => s.set 0x20469b 0 ((0xfffffffffffffff3#64))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x20469b
      (mov_r64_imm32_effect_step 0x204694 0x48 0xc0 (by decide) (by decide) (by decide) 0xfffffff3)
      (mov_r64_imm32_effect_exact 0x204694 0x48 0xc0 (by decide) (by decide) (by decide) 0xfffffff3)
      h.pc b204694 rfl rfl
    have z : Changed r k root 0x20469b 0 ((0xfffffffffffffff3#64)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl)
    exact u.change z (rfl)

def i20469b : Site where
  pc := 0x20469b
  step := fun s => (s.go 0x20469e).signal 4 (((((s.g 2).setWidth 8) &&& (0x3#8)) == 0))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x20469e
      (test_r8_imm8_low_effect_step 0x20469b 0xc2 0x3 (by decide) (by decide) (by decide))
      (test_r8_imm8_low_effect_exact 0x20469b 0xc2 0x3 (by decide) (by decide) (by decide))
      h.pc b20469b rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    have f : (flags t).ZF = ((((reg (stage r k) 2).setWidth 8) &&& (0x3#8)) == 0) := e.flags.2.2.2.1
    refine signal (u.keep z) ?_
    rw [cc,(Fetched.result edge o).next o]
    change (flags t).ZF = _
    rw [f]
    exact (by rw [u.regs])

def i20469e : Site where
  pc := 0x20469e
  step := fun s => s.go (if (!s.bit) then 0x20462d else 0x2046a0)
  guard := fun s _ => s.test = 4
  sound := by
    intro r k root P s o h map u g
    exact u.keep (cond8 o h 5 0x8d (!s.bit) (u.ne g) b20469e (by decide))

def i2046a0 : Site where
  pc := 0x2046a0
  step := fun s => s.set 0x2046a7 1 ((0xffffffffffffffe4#64))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x2046a7
      (mov_r64_imm32_effect_step 0x2046a0 0x48 0xc1 (by decide) (by decide) (by decide) 0xffffffe4)
      (mov_r64_imm32_effect_exact 0x2046a0 0x48 0xc1 (by decide) (by decide) (by decide) 0xffffffe4)
      h.pc b2046a0 rfl rfl
    have z : Changed r k root 0x2046a7 1 ((0xffffffffffffffe4#64)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl)
    exact u.change z (rfl)

def i2046a7 : Site where
  pc := 0x2046a7
  step := fun s => (s.go 0x2046af).signal 4 (condHolds 4 (cmpSpec (memLoad s.ram (0x4292e0) 64) (0xffffffffffffffff#64)))
  guard := fun s _ => Readable s (0x4292e0) 8
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.rip 0x224c31).addr (stage r k) 0x2046af = 0x4292e0 := by
      change 0x4292e0 = _
      exact rfl
    have rd := (u.backed g).busData
    rw [←addr] at rd
    obtain ⟨t,edge,e⟩ := plain h 0x2046af
      (cmp_m64_imm8_effect_step_data 0x2046a7 0x48 (by decide) (.rip 0x224c31) (by decide) (by decide) (by decide) 0xff)
      (cmp_m64_imm8_effect_exact_data 0x2046a7 0x48 (by decide) (.rip 0x224c31) (by decide) (by decide) (by decide) 0xff)
      ⟨h.pc,rd.limit,rd⟩ b2046a7 rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    have f : flags t = cmpSpec (memLoad (stage r k).external ((AddrMode.rip 0x224c31).addr (stage r k) 0x2046af) 64) (0xffffffffffffffff#64) := exactFlags e.flags
    refine signal (u.keep z) ?_
    rw [cc,(Fetched.result edge o).next o]
    change condHolds 4 (flags t) = _
    rw [f]
    exact (by rw [Backed.load (n := 64) rd,stage_ram,addr,u.load 64 g])

def i2046af : Site where
  pc := 0x2046af
  step := fun s => s.go (if s.bit then 0x2047ae else 0x2046b5)
  guard := fun s _ => s.test = 4
  sound := by
    intro r k root P s o h map u g
    exact u.keep (cond32 o h 4 0xf9 s.bit (u.cond g (by decide)) b2046af (by decide))

def i2046b5 : Site where
  pc := 0x2046b5
  step := fun s => s.set 0x2046bc 14 ((((s.g 14).setWidth 32) &&& (0x1ff#32)).setWidth 64)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x2046bc
      (and_r32_imm32_rex_effect_step 0x2046b5 0x41 0xe6 0x1ff (by decide) (by decide) (by decide))
      (and_r32_imm32_rex_effect_exact 0x2046b5 0x41 0xe6 0x1ff (by decide) (by decide) (by decide))
      h.pc b2046b5 rfl rfl
    have z : Changed r k root 0x2046bc 14 ((((reg (stage r k) 14).setWidth 32) &&& (0x1ff#32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 14,.flags,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i2046bc : Site where
  pc := 0x2046bc
  step := fun s => s.set 0x2046c3 14 ((((s.g 14).setWidth 32) ||| (0x4000#32)).setWidth 64)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x2046c3
      (or_r32_imm32_rex_effect_step 0x2046bc 0x41 0xce 0x4000 (by decide) (by decide) (by decide))
      (or_r32_imm32_rex_effect_exact 0x2046bc 0x41 0xce 0x4000 (by decide) (by decide) (by decide))
      h.pc b2046bc rfl rfl
    have z : Changed r k root 0x2046c3 14 ((((reg (stage r k) 14).setWidth 32) ||| (0x4000#32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 14,.flags,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i2046c3 : Site where
  pc := 0x2046c3
  step := fun s => s.set 0x2046c9 13 (((0x1#32)).setWidth 64)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x2046c9
      (mov_r32_imm32_rex_effect_step 0x2046c3 0x41 0xbd (by decide) (by unfold MovImmOpcode; decide) 0x1)
      (mov_r32_imm32_rex_effect_exact 0x2046c3 0x41 0xbd (by decide) (by unfold MovImmOpcode; decide) 0x1)
      h.pc b2046c3 rfl rfl
    have z : Changed r k root 0x2046c9 13 (((0x1#32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 13,.rip]; simp; exact ne) rfl)
    exact u.change z (rfl)

def i2046c9 : Site where
  pc := 0x2046c9
  step := fun s => s.set 0x2046cf 12 (((0x224b70#32)).setWidth 64)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x2046cf
      (mov_r32_imm32_rex_effect_step 0x2046c9 0x41 0xbc (by decide) (by unfold MovImmOpcode; decide) 0x224b70)
      (mov_r32_imm32_rex_effect_exact 0x2046c9 0x41 0xbc (by decide) (by unfold MovImmOpcode; decide) 0x224b70)
      h.pc b2046c9 rfl rfl
    have z : Changed r k root 0x2046cf 12 (((0x224b70#32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 12,.rip]; simp; exact ne) rfl)
    exact u.change z (rfl)

def i2046cf : Site where
  pc := 0x2046cf
  step := fun s => s.write 0x2046d3 (s.g 5 + 0xffffffffffffffc0) (s.g 14)
  guard := fun s P => WritableBytes s (s.g 5 + 0xffffffffffffffc0) 8 P
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 5 (.d8 0xc0)).addr (stage r k) 0x2046d3 = s.g 5 + 0xffffffffffffffc0 := by
      change reg (stage r k) 5 + 0xffffffffffffffc0 = _
      exact (by rw [u.regs])
    have wr := u.writeOk g
    rw [←stage_ram,←addr] at wr
    obtain ⟨t,st⟩ := store h 0x2046d3 (reg (stage r k) 14) wr
      (mov_m64_r64_effect_step_data 0x2046cf 0x4c (by decide) 6 (.base 5 (.d8 0xc0)) (by decide) (by decide) (by decide))
      (mov_m64_r64_effect_exact_data 0x2046cf 0x4c (by decide) 6 (.base 5 (.d8 0xc0)) (by decide) (by decide) (by decide))
      ⟨h.pc,wr.valid root⟩ b2046cf (by exact Lift.applyWrites_mem_external _ _ _) rfl
      (by intro j; simp [movM64R64Effect])
    rw [addr] at st
    exact u.store g o h.covered st (by rw [u.regs])

def i2046d3 : Site where
  pc := 0x2046d3
  step := fun s => s.go 0x2046e0
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x2046e0
      (nop_m_effect_step 0x2046d3 [0x66,0x66,0x66,0x66,0x2e] (by simp [NopPrefix] <;> decide) (by decide) (.sib 0 (some 0) 0 (.d32 0x0)) (by decide) (by decide) (by decide))
      (nop_m_effect_exact 0x2046d3 [0x66,0x66,0x66,0x66,0x2e] (by simp [NopPrefix] <;> decide) (by decide) (.sib 0 (some 0) 0 (.d32 0x0)) (by decide) (by decide) (by decide))
      h.pc b2046d3 rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    exact u.keep z

def i2046e0 : Site where
  pc := 0x2046e0
  step := fun s => s.set 0x2046e7 3 (BitVec.ofInt 64 ((s.g 13).toInt * (0x2068#64).toInt))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x2046e7
      (imul_r64_r64_imm32_effect_step 0x2046e0 0x49 (by decide) 0xdd (by decide) 0x2068)
      (imul_r64_r64_imm32_effect_exact 0x2046e0 0x49 (by decide) 0xdd (by decide) 0x2068)
      h.pc b2046e0 rfl rfl
    have z : Changed r k root 0x2046e7 3 (BitVec.ofInt 64 ((reg (stage r k) 13).toInt * (0x2068#64).toInt)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 3,.flags,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i2046e7 : Site where
  pc := 0x2046e7
  step := fun s => s.set 0x2046ee 15 ((memLoad s.ram (s.g 3 + 0x222ae0) 64))
  guard := fun s _ => Readable s (s.g 3 + 0x222ae0) 8
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 3 (.d32 0x222ae0)).addr (stage r k) 0x2046ee = s.g 3 + 0x222ae0 := by
      change reg (stage r k) 3 + 0x222ae0 = _
      exact (by rw [u.regs])
    have rd := (u.backed g).busData
    rw [←addr] at rd
    obtain ⟨t,edge,e⟩ := plain h 0x2046ee
      (mov_r64_m64_effect_step_data 0x2046e7 0x4c (by decide) 7 (.base 3 (.d32 0x222ae0)) (by decide) (by decide) (by decide))
      (mov_r64_m64_effect_exact_data 0x2046e7 0x4c (by decide) 7 (.base 3 (.d32 0x222ae0)) (by decide) (by decide) (by decide))
      ⟨h.pc,rd.limit,rd⟩ b2046e7 rfl rfl
    have z : Changed r k root 0x2046ee 15 ((memLoad (stage r k).external ((AddrMode.base 3 (.d32 0x222ae0)).addr (stage r k) 0x2046ee) 64)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 15,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [Backed.load (n := 64) rd,stage_ram,addr,u.load 64 g])

def i2046ee : Site where
  pc := 0x2046ee
  step := fun s => (s.go 0x2046f1).signal 4 ((((s.g 15) &&& (s.g 15)) == 0))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x2046f1
      (test_r64_r64_effect_step 0x2046ee 0x4d 0xff (by decide) (by decide))
      (test_r64_r64_effect_exact 0x2046ee 0x4d 0xff (by decide) (by decide))
      h.pc b2046ee rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    have f : (flags t).ZF = (((reg (stage r k) 15) &&& (reg (stage r k) 15)) == 0) := e.flags.2.2.2.1
    refine signal (u.keep z) ?_
    rw [cc,(Fetched.result edge o).next o]
    change (flags t).ZF = _
    rw [f]
    exact (by rw [u.regs])

def i2046f1 : Site where
  pc := 0x2046f1
  step := fun s => s.go (if (!s.bit) then 0x20477a else 0x2046f7)
  guard := fun s _ => s.test = 4
  sound := by
    intro r k root P s o h map u g
    exact u.keep (cond32 o h 5 0x83 (!s.bit) (u.ne g) b2046f1 (by decide))

def i2046f7 : Site where
  pc := 0x2046f7
  step := fun s => s.set 0x2046fe 14 ((s.g 3 + 0x222ae0))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x2046fe
      (lea_r64_effect_step 0x2046f7 0x4c (by decide) 6 (.base 3 (.d32 0x222ae0)) (by decide) (by decide) (by decide))
      (lea_r64_effect_exact 0x2046f7 0x4c (by decide) 6 (.base 3 (.d32 0x222ae0)) (by decide) (by decide) (by decide))
      h.pc b2046f7 rfl rfl
    have z : Changed r k root 0x2046fe 14 ((reg (stage r k) 3 + 0x222ae0)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 14,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i2046fe : Site where
  pc := 0x2046fe
  step := fun s => s.set 0x204703 2 (((0x2068#32)).setWidth 64)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204703
      (mov_r32_imm32_effect_step 0x2046fe 0xba (by unfold MovImmOpcode; decide) 0x2068)
      (mov_r32_imm32_effect_exact 0x2046fe 0xba (by unfold MovImmOpcode; decide) 0x2068)
      h.pc b2046fe rfl rfl
    have z : Changed r k root 0x204703 2 (((0x2068#32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl)
    exact u.change z (rfl)

def i204703 : Site where
  pc := 0x204703
  step := fun s => s.set 0x204706 7 ((s.g 14))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204706
      (mov_r64_r64_effect_step 0x204703 0x4c 0xf7 (by decide) (by decide))
      (mov_r64_r64_effect_exact 0x204703 0x4c 0xf7 (by decide) (by decide))
      h.pc b204703 rfl rfl
    have z : Changed r k root 0x204706 7 ((reg (stage r k) 14)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i204706 : Site where
  pc := 0x204706
  step := fun s => s.set 0x204708 6 ((((s.g 6).setWidth 32) ^^^ ((s.g 6).setWidth 32)).setWidth 64)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204708
      (xor_r32_r32_effect_step 0x204706 0xf6 (by decide))
      (xor_r32_r32_effect_exact 0x204706 0xf6 (by decide))
      h.pc b204706 rfl rfl
    have z : Changed r k root 0x204708 6 ((((reg (stage r k) 6).setWidth 32) ^^^ ((reg (stage r k) 6).setWidth 32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 6,.flags,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i204708 : Site where
  pc := 0x204708
  step := fun s => s.push 0x206ef0 0x20470d
  guard := fun s P => StackSlot s P
  sound := by
    intro r k root P s o h map u g
    exact u.push g (call o h (by rw [u.regs]) (u.cell g.cell) 0x27e3 b204708 (by decide)) rfl

def i20470d : Site where
  pc := 0x20470d
  step := fun s => s.set 0x204714 0 ((memLoad s.ram (0x4292e0) 64))
  guard := fun s _ => Readable s (0x4292e0) 8
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.rip 0x224bcc).addr (stage r k) 0x204714 = 0x4292e0 := by
      change 0x4292e0 = _
      exact rfl
    have rd := (u.backed g).busData
    rw [←addr] at rd
    obtain ⟨t,edge,e⟩ := plain h 0x204714
      (mov_r64_m64_effect_step_data 0x20470d 0x48 (by decide) 0 (.rip 0x224bcc) (by decide) (by decide) (by decide))
      (mov_r64_m64_effect_exact_data 0x20470d 0x48 (by decide) 0 (.rip 0x224bcc) (by decide) (by decide) (by decide))
      ⟨h.pc,rd.limit,rd⟩ b20470d rfl rfl
    have z : Changed r k root 0x204714 0 ((memLoad (stage r k).external ((AddrMode.rip 0x224bcc).addr (stage r k) 0x204714) 64)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [Backed.load (n := 64) rd,stage_ram,addr,u.load 64 g])

def i204714 : Site where
  pc := 0x204714
  step := fun s => s.write 0x204717 (s.g 14 + 0x0) (s.g 0)
  guard := fun s P => WritableBytes s (s.g 14 + 0x0) 8 P
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 14 .none).addr (stage r k) 0x204717 = s.g 14 + 0x0 := by
      change reg (stage r k) 14 + 0x0 = _
      exact (by rw [u.regs])
    have wr := u.writeOk g
    rw [←stage_ram,←addr] at wr
    obtain ⟨t,st⟩ := store h 0x204717 (reg (stage r k) 0) wr
      (mov_m64_r64_effect_step_data 0x204714 0x49 (by decide) 0 (.base 14 .none) (by decide) (by decide) (by decide))
      (mov_m64_r64_effect_exact_data 0x204714 0x49 (by decide) 0 (.base 14 .none) (by decide) (by decide) (by decide))
      ⟨h.pc,wr.valid root⟩ b204714 (by exact Lift.applyWrites_mem_external _ _ _) rfl
      (by intro j; simp [movM64R64Effect])
    rw [addr] at st
    exact u.store g o h.covered st (by rw [u.regs])

def i204717 : Site where
  pc := 0x204717
  step := fun s => s.set 0x20471b 14 ((memLoad s.ram (s.g 5 + 0xffffffffffffffc0) 64))
  guard := fun s _ => Readable s (s.g 5 + 0xffffffffffffffc0) 8
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 5 (.d8 0xc0)).addr (stage r k) 0x20471b = s.g 5 + 0xffffffffffffffc0 := by
      change reg (stage r k) 5 + 0xffffffffffffffc0 = _
      exact (by rw [u.regs])
    have rd := (u.backed g).busData
    rw [←addr] at rd
    obtain ⟨t,edge,e⟩ := plain h 0x20471b
      (mov_r64_m64_effect_step_data 0x204717 0x4c (by decide) 6 (.base 5 (.d8 0xc0)) (by decide) (by decide) (by decide))
      (mov_r64_m64_effect_exact_data 0x204717 0x4c (by decide) 6 (.base 5 (.d8 0xc0)) (by decide) (by decide) (by decide))
      ⟨h.pc,rd.limit,rd⟩ b204717 rfl rfl
    have z : Changed r k root 0x20471b 14 ((memLoad (stage r k).external ((AddrMode.base 5 (.d8 0xc0)).addr (stage r k) 0x20471b) 64)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 14,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [Backed.load (n := 64) rd,stage_ram,addr,u.load 64 g])

def i20471b : Site where
  pc := 0x20471b
  step := fun s => s.set 0x20471e 0 ((s.g 0) + 1)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x20471e
      (inc_r64_effect_step 0x20471b 0x48 0xc0 (by decide) (by decide) (by decide))
      (inc_r64_effect_exact 0x20471b 0x48 0xc0 (by decide) (by decide) (by decide))
      h.pc b20471b rfl rfl
    have z : Changed r k root 0x20471e 0 ((reg (stage r k) 0) + 1) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i20471e : Site where
  pc := 0x20471e
  step := fun s => s.write 0x204725 (0x4292e0) (s.g 0)
  guard := fun s P => WritableBytes s (0x4292e0) 8 P
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.rip 0x224bbb).addr (stage r k) 0x204725 = 0x4292e0 := by
      change 0x4292e0 = _
      exact rfl
    have wr := u.writeOk g
    rw [←stage_ram,←addr] at wr
    obtain ⟨t,st⟩ := store h 0x204725 (reg (stage r k) 0) wr
      (mov_m64_r64_effect_step_data 0x20471e 0x48 (by decide) 0 (.rip 0x224bbb) (by decide) (by decide) (by decide))
      (mov_m64_r64_effect_exact_data 0x20471e 0x48 (by decide) 0 (.rip 0x224bbb) (by decide) (by decide) (by decide))
      ⟨h.pc,wr.valid root⟩ b20471e (by exact Lift.applyWrites_mem_external _ _ _) rfl
      (by intro j; simp [movM64R64Effect])
    rw [addr] at st
    exact u.store g o h.covered st (by rw [u.regs])

def i204725 : Site where
  pc := 0x204725
  step := fun s => s.write 0x20472c (s.g 3 + 0x222af0) ((s.g 14).setWidth 32)
  guard := fun s P => WritableBytes s (s.g 3 + 0x222af0) 4 P
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 3 (.d32 0x222af0)).addr (stage r k) 0x20472c = s.g 3 + 0x222af0 := by
      change reg (stage r k) 3 + 0x222af0 = _
      exact (by rw [u.regs])
    have wr := u.writeOk g
    rw [←stage_ram,←addr] at wr
    obtain ⟨t,st⟩ := store h 0x20472c ((reg (stage r k) 14).setWidth 32) wr
      (mov_m32_r32_effect_step_data 0x204725 0x44 (by decide) 6 (.base 3 (.d32 0x222af0)) (by decide) (by decide) (by decide))
      (mov_m32_r32_effect_exact_data 0x204725 0x44 (by decide) 6 (.base 3 (.d32 0x222af0)) (by decide) (by decide) (by decide))
      ⟨h.pc,wr.valid root⟩ b204725 (by exact Lift.applyWrites_mem_external _ _ _) rfl
      (by intro j; simp [movM32R32Effect])
    rw [addr] at st
    exact u.store g o h.covered st (by rw [u.regs])

def i20472c : Site where
  pc := 0x20472c
  step := fun s => s.set 0x20472f 0 (((memLoad s.ram (s.g 5 + 0xffffffffffffffd4) 32)).setWidth 64)
  guard := fun s _ => Readable s (s.g 5 + 0xffffffffffffffd4) 4
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 5 (.d8 0xd4)).addr (stage r k) 0x20472f = s.g 5 + 0xffffffffffffffd4 := by
      change reg (stage r k) 5 + 0xffffffffffffffd4 = _
      exact (by rw [u.regs])
    have rd := (u.backed g).busData
    rw [←addr] at rd
    obtain ⟨t,edge,e⟩ := plain h 0x20472f
      (mov_r32_m32_low_effect_step_data 0x20472c 0 (.base 5 (.d8 0xd4)) (by decide) (by decide) (by decide))
      (mov_r32_m32_low_effect_exact_data 0x20472c 0 (.base 5 (.d8 0xd4)) (by decide) (by decide) (by decide))
      ⟨h.pc,rd.limit,rd⟩ b20472c rfl rfl
    have z : Changed r k root 0x20472f 0 (((memLoad (stage r k).external ((AddrMode.base 5 (.d8 0xd4)).addr (stage r k) 0x20472f) 32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [Backed.load (n := 32) rd,stage_ram,addr,u.load 32 g])

def i20472f : Site where
  pc := 0x20472f
  step := fun s => s.write 0x204735 (s.g 3 + 0x222af4) ((s.g 0).setWidth 32)
  guard := fun s P => WritableBytes s (s.g 3 + 0x222af4) 4 P
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 3 (.d32 0x222af4)).addr (stage r k) 0x204735 = s.g 3 + 0x222af4 := by
      change reg (stage r k) 3 + 0x222af4 = _
      exact (by rw [u.regs])
    have wr := u.writeOk g
    rw [←stage_ram,←addr] at wr
    obtain ⟨t,st⟩ := store h 0x204735 ((reg (stage r k) 0).setWidth 32) wr
      (mov_m32_r32_low_effect_step_data 0x20472f 0 (.base 3 (.d32 0x222af4)) (by decide) (by decide) (by decide))
      (mov_m32_r32_low_effect_exact_data 0x20472f 0 (.base 3 (.d32 0x222af4)) (by decide) (by decide) (by decide))
      ⟨h.pc,wr.valid root⟩ b20472f (by exact Lift.applyWrites_mem_external _ _ _) rfl
      (by intro j; simp [movM32R32LowEffect])
    rw [addr] at st
    exact u.store g o h.covered st (by rw [u.regs])

def i204735 : Site where
  pc := 0x204735
  step := fun s => s.set 0x204739 0 ((memLoad s.ram (s.g 5 + 0xffffffffffffffb8) 64))
  guard := fun s _ => Readable s (s.g 5 + 0xffffffffffffffb8) 8
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 5 (.d8 0xb8)).addr (stage r k) 0x204739 = s.g 5 + 0xffffffffffffffb8 := by
      change reg (stage r k) 5 + 0xffffffffffffffb8 = _
      exact (by rw [u.regs])
    have rd := (u.backed g).busData
    rw [←addr] at rd
    obtain ⟨t,edge,e⟩ := plain h 0x204739
      (mov_r64_m64_effect_step_data 0x204735 0x48 (by decide) 0 (.base 5 (.d8 0xb8)) (by decide) (by decide) (by decide))
      (mov_r64_m64_effect_exact_data 0x204735 0x48 (by decide) 0 (.base 5 (.d8 0xb8)) (by decide) (by decide) (by decide))
      ⟨h.pc,rd.limit,rd⟩ b204735 rfl rfl
    have z : Changed r k root 0x204739 0 ((memLoad (stage r k).external ((AddrMode.base 5 (.d8 0xb8)).addr (stage r k) 0x204739) 64)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [Backed.load (n := 64) rd,stage_ram,addr,u.load 64 g])

def i204739 : Site where
  pc := 0x204739
  step := fun s => s.write 0x20473f (s.g 3 + 0x222af8) ((s.g 0).setWidth 32)
  guard := fun s P => WritableBytes s (s.g 3 + 0x222af8) 4 P
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 3 (.d32 0x222af8)).addr (stage r k) 0x20473f = s.g 3 + 0x222af8 := by
      change reg (stage r k) 3 + 0x222af8 = _
      exact (by rw [u.regs])
    have wr := u.writeOk g
    rw [←stage_ram,←addr] at wr
    obtain ⟨t,st⟩ := store h 0x20473f ((reg (stage r k) 0).setWidth 32) wr
      (mov_m32_r32_low_effect_step_data 0x204739 0 (.base 3 (.d32 0x222af8)) (by decide) (by decide) (by decide))
      (mov_m32_r32_low_effect_exact_data 0x204739 0 (.base 3 (.d32 0x222af8)) (by decide) (by decide) (by decide))
      ⟨h.pc,wr.valid root⟩ b204739 (by exact Lift.applyWrites_mem_external _ _ _) rfl
      (by intro j; simp [movM32R32LowEffect])
    rw [addr] at st
    exact u.store g o h.covered st (by rw [u.regs])

def i20473f : Site where
  pc := 0x20473f
  step := fun s => s.write 0x204749 (s.g 3 + 0x222afc) (0x1#32)
  guard := fun s P => WritableBytes s (s.g 3 + 0x222afc) 4 P
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 3 (.d32 0x222afc)).addr (stage r k) 0x204749 = s.g 3 + 0x222afc := by
      change reg (stage r k) 3 + 0x222afc = _
      exact (by rw [u.regs])
    have wr := u.writeOk g
    rw [←stage_ram,←addr] at wr
    obtain ⟨t,st⟩ := store h 0x204749 (0x1#32) wr
      (mov_m32_imm32_effect_step_data 0x20473f (.base 3 (.d32 0x222afc)) (by decide) (by decide) (by decide) 0x1)
      (mov_m32_imm32_effect_exact_data 0x20473f (.base 3 (.d32 0x222afc)) (by decide) (by decide) (by decide) 0x1)
      ⟨h.pc,wr.valid root⟩ b20473f (by exact Lift.applyWrites_mem_external _ _ _) rfl
      (by intro j; simp [movM32Imm32Effect])
    rw [addr] at st
    exact u.store g o h.covered st (rfl)

def i204749 : Site where
  pc := 0x204749
  step := fun s => s.set 0x20474b 0 ((((s.g 0).setWidth 32) ^^^ ((s.g 0).setWidth 32)).setWidth 64)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x20474b
      (xor_r32_r32_effect_step 0x204749 0xc0 (by decide))
      (xor_r32_r32_effect_exact 0x204749 0xc0 (by decide))
      h.pc b204749 rfl rfl
    have z : Changed r k root 0x20474b 0 ((((reg (stage r k) 0).setWidth 32) ^^^ ((reg (stage r k) 0).setWidth 32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i20474b : Site where
  pc := 0x20474b
  step := fun s => s.go 0x204750
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204750
      (nop_m_effect_step 0x20474b [] (by simp [NopPrefix] <;> decide) (by decide) (.sib 0 (some 0) 0 (.d8 0x0)) (by decide) (by decide) (by decide))
      (nop_m_effect_exact 0x20474b [] (by simp [NopPrefix] <;> decide) (by decide) (.sib 0 (some 0) 0 (.d8 0x0)) (by decide) (by decide) (by decide))
      h.pc b20474b rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    exact u.keep z

def i204750 : Site where
  pc := 0x204750
  step := fun s => s.set 0x204757 1 (((memLoad s.ram (s.g 0 + 0x629400) 8).setWidth 32).setWidth 64)
  guard := fun s _ => Readable s (s.g 0 + 0x629400) 1
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 0 (.d32 0x629400)).addr (stage r k) 0x204757 = s.g 0 + 0x629400 := by
      change reg (stage r k) 0 + 0x629400 = _
      exact (by rw [u.regs])
    have rd := (u.backed g).busData
    rw [←addr] at rd
    obtain ⟨t,edge,e⟩ := plain h 0x204757
      (movzx_r32_m8_effect_step_data 0x204750 1 (.base 0 (.d32 0x629400)) (by decide) (by decide) (by decide))
      (movzx_r32_m8_effect_exact_data 0x204750 1 (.base 0 (.d32 0x629400)) (by decide) (by decide) (by decide))
      ⟨h.pc,rd.limit,rd⟩ b204750 rfl rfl
    have z : Changed r k root 0x204757 1 (((memLoad (stage r k).external ((AddrMode.base 0 (.d32 0x629400)).addr (stage r k) 0x204757) 8).setWidth 32).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [Backed.load (n := 8) rd,stage_ram,addr,u.load 8 g])

def i204757 : Site where
  pc := 0x204757
  step := fun s => (s.go 0x204759).signal 4 (((((s.g 1).setWidth 8) &&& ((s.g 1).setWidth 8)) == 0))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204759
      (test_r8_r8_effect_step 0x204757 0xc9 (by decide) (by decide) (by decide))
      (test_r8_r8_effect_exact 0x204757 0xc9 (by decide) (by decide) (by decide))
      h.pc b204757 rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    have f : (flags t).ZF = ((((reg (stage r k) 1).setWidth 8) &&& ((reg (stage r k) 1).setWidth 8)) == 0) := e.flags.2.2.2.1
    refine signal (u.keep z) ?_
    rw [cc,(Fetched.result edge o).next o]
    change (flags t).ZF = _
    rw [f]
    exact (by rw [u.regs])

def i204759 : Site where
  pc := 0x204759
  step := fun s => s.go (if s.bit then 0x20476d else 0x20475b)
  guard := fun s _ => s.test = 4
  sound := by
    intro r k root P s o h map u g
    exact u.keep (cond8 o h 4 0x12 s.bit (u.cond g (by decide)) b204759 (by decide))

def i20475b : Site where
  pc := 0x20475b
  step := fun s => s.write 0x20475f (s.g 12 + (s.g 0 <<< 0) + 0x0) ((s.g 1).setWidth 8)
  guard := fun s P => WritableBytes s (s.g 12 + (s.g 0 <<< 0) + 0x0) 1 P
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.sib 12 (some 0) 0 .none).addr (stage r k) 0x20475f = s.g 12 + (s.g 0 <<< 0) + 0x0 := by
      change reg (stage r k) 12 + (reg (stage r k) 0 <<< 0) + 0x0 = _
      exact (by rw [u.regs,u.regs])
    have wr := u.writeOk g
    rw [←stage_ram,←addr] at wr
    obtain ⟨t,st⟩ := store h 0x20475f ((reg (stage r k) 1).setWidth 8) wr
      (mov_m8_r8_rex_effect_step_data 0x20475b 0x41 (by decide) 1 (.sib 12 (some 0) 0 .none) (by decide) (by decide) (by decide))
      (mov_m8_r8_rex_effect_exact_data 0x20475b 0x41 (by decide) 1 (.sib 12 (some 0) 0 .none) (by decide) (by decide) (by decide))
      ⟨h.pc,wr.valid root⟩ b20475b (by exact Lift.applyWrites_mem_external _ _ _) rfl
      (by intro j; simp [movM8R8Effect])
    rw [addr] at st
    exact u.store g o h.covered st (by rw [u.regs])

def i20475f : Site where
  pc := 0x20475f
  step := fun s => s.set 0x204762 0 ((s.g 0) + 1)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204762
      (inc_r64_effect_step 0x20475f 0x48 0xc0 (by decide) (by decide) (by decide))
      (inc_r64_effect_exact 0x20475f 0x48 0xc0 (by decide) (by decide) (by decide))
      h.pc b20475f rfl rfl
    have z : Changed r k root 0x204762 0 ((reg (stage r k) 0) + 1) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i204762 : Site where
  pc := 0x204762
  step := fun s => (s.go 0x204766).signal 4 (condHolds 4 (cmpSpec (s.g 0) (0x3c#64)))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204766
      (cmp_r64_imm8_effect_step 0x204762 0x48 0xf8 0x3c (by decide) (by decide) (by decide))
      (cmp_r64_imm8_effect_exact 0x204762 0x48 0xf8 0x3c (by decide) (by decide) (by decide))
      h.pc b204762 rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    have f : flags t = cmpSpec (reg (stage r k) 0) (0x3c#64) := exactFlags e.flags
    refine signal (u.keep z) ?_
    rw [cc,(Fetched.result edge o).next o]
    change condHolds 4 (flags t) = _
    rw [f]
    exact (by rw [u.regs])

def i204766 : Site where
  pc := 0x204766
  step := fun s => s.go (if (!s.bit) then 0x204750 else 0x204768)
  guard := fun s _ => s.test = 4
  sound := by
    intro r k root P s o h map u g
    exact u.keep (cond8 o h 5 0xe8 (!s.bit) (u.ne g) b204766 (by decide))

def i204768 : Site where
  pc := 0x204768
  step := fun s => s.set 0x20476d 0 (((0x3c#32)).setWidth 64)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x20476d
      (mov_r32_imm32_effect_step 0x204768 0xb8 (by unfold MovImmOpcode; decide) 0x3c)
      (mov_r32_imm32_effect_exact 0x204768 0xb8 (by unfold MovImmOpcode; decide) 0x3c)
      h.pc b204768 rfl rfl
    have z : Changed r k root 0x20476d 0 (((0x3c#32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl)
    exact u.change z (rfl)

def i20476d : Site where
  pc := 0x20476d
  step := fun s => s.set 0x20476f 0 ((((s.g 0).setWidth 32)).setWidth 64)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x20476f
      (mov_r32_r32_effect_step 0x20476d 0xc0 (by decide))
      (mov_r32_r32_effect_exact 0x20476d 0xc0 (by decide))
      h.pc b20476d rfl rfl
    have z : Changed r k root 0x20476f 0 ((((reg (stage r k) 0).setWidth 32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i20476f : Site where
  pc := 0x20476f
  step := fun s => s.write 0x204777 (s.g 3 + (s.g 0 <<< 0) + 0x222b08) (0x0#8)
  guard := fun s P => WritableBytes s (s.g 3 + (s.g 0 <<< 0) + 0x222b08) 1 P
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.sib 3 (some 0) 0 (.d32 0x222b08)).addr (stage r k) 0x204777 = s.g 3 + (s.g 0 <<< 0) + 0x222b08 := by
      change reg (stage r k) 3 + (reg (stage r k) 0 <<< 0) + 0x222b08 = _
      exact (by rw [u.regs,u.regs])
    have wr := u.writeOk g
    rw [←stage_ram,←addr] at wr
    obtain ⟨t,st⟩ := store h 0x204777 (0x0#8) wr
      (mov_m8_imm8_effect_step_data 0x20476f (.sib 3 (some 0) 0 (.d32 0x222b08)) (by decide) (by decide) (by decide) 0x0)
      (mov_m8_imm8_effect_exact_data 0x20476f (.sib 3 (some 0) 0 (.d32 0x222b08)) (by decide) (by decide) (by decide) 0x0)
      ⟨h.pc,wr.valid root⟩ b20476f (by exact Lift.applyWrites_mem_external _ _ _) rfl
      (by intro j; simp [movM8Imm8Effect])
    rw [addr] at st
    exact u.store g o h.covered st (rfl)

def i204777 : Site where
  pc := 0x204777
  step := fun s => s.set 0x20477a 0 ((s.g 13))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x20477a
      (mov_r64_r64_effect_step 0x204777 0x4c 0xe8 (by decide) (by decide))
      (mov_r64_r64_effect_exact 0x204777 0x4c 0xe8 (by decide) (by decide))
      h.pc b204777 rfl rfl
    have z : Changed r k root 0x20477a 0 ((reg (stage r k) 13)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i20477a : Site where
  pc := 0x20477a
  step := fun s => (s.go 0x20477d).signal 4 ((((s.g 15) &&& (s.g 15)) == 0))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x20477d
      (test_r64_r64_effect_step 0x20477a 0x4d 0xff (by decide) (by decide))
      (test_r64_r64_effect_exact 0x20477a 0x4d 0xff (by decide) (by decide))
      h.pc b20477a rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    have f : (flags t).ZF = (((reg (stage r k) 15) &&& (reg (stage r k) 15)) == 0) := e.flags.2.2.2.1
    refine signal (u.keep z) ?_
    rw [cc,(Fetched.result edge o).next o]
    change (flags t).ZF = _
    rw [f]
    exact (by rw [u.regs])

def i20477d : Site where
  pc := 0x20477d
  step := fun s => s.go (if s.bit then 0x2047ab else 0x20477f)
  guard := fun s _ => s.test = 4
  sound := by
    intro r k root P s o h map u g
    exact u.keep (cond8 o h 4 0x2c s.bit (u.cond g (by decide)) b20477d (by decide))

def i20477f : Site where
  pc := 0x20477f
  step := fun s => s.set 0x204782 13 ((s.g 13) + 1)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204782
      (inc_r64_effect_step 0x20477f 0x49 0xc5 (by decide) (by decide) (by decide))
      (inc_r64_effect_exact 0x20477f 0x49 0xc5 (by decide) (by decide) (by decide))
      h.pc b20477f rfl rfl
    have z : Changed r k root 0x204782 13 ((reg (stage r k) 13) + 1) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 13,.flags,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i204782 : Site where
  pc := 0x204782
  step := fun s => s.set 0x204789 12 ((s.g 12) + (0x2068#64))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204789
      (add_r64_imm32_effect_step 0x204782 0x49 0xc4 0x2068 (by decide) (by decide) (by decide))
      (add_r64_imm32_effect_exact 0x204782 0x49 0xc4 0x2068 (by decide) (by decide) (by decide))
      h.pc b204782 rfl rfl
    have z : Changed r k root 0x204789 12 ((reg (stage r k) 12) + (0x2068#64)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 12,.flags,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i204789 : Site where
  pc := 0x204789
  step := fun s => (s.go 0x204790).signal 4 (condHolds 4 (cmpSpec (s.g 13) (0x100#64)))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204790
      (cmp_r64_imm32_effect_step 0x204789 0x49 0xfd 0x100 (by decide) (by decide) (by decide))
      (cmp_r64_imm32_effect_exact 0x204789 0x49 0xfd 0x100 (by decide) (by decide) (by decide))
      h.pc b204789 rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    have f : flags t = cmpSpec (reg (stage r k) 13) (0x100#64) := exactFlags e.flags
    refine signal (u.keep z) ?_
    rw [cc,(Fetched.result edge o).next o]
    change condHolds 4 (flags t) = _
    rw [f]
    exact (by rw [u.regs])

def i204790 : Site where
  pc := 0x204790
  step := fun s => s.go (if (!s.bit) then 0x2046e0 else 0x204796)
  guard := fun s _ => s.test = 4
  sound := by
    intro r k root P s o h map u g
    exact u.keep (cond32 o h 5 0xffffff4a (!s.bit) (u.ne g) b204790 (by decide))

def i204796 : Site where
  pc := 0x204796
  step := fun s => s.set 0x20479d 1 ((0xffffffffffffffe4#64))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x20479d
      (mov_r64_imm32_effect_step 0x204796 0x48 0xc1 (by decide) (by decide) (by decide) 0xffffffe4)
      (mov_r64_imm32_effect_exact 0x204796 0x48 0xc1 (by decide) (by decide) (by decide) 0xffffffe4)
      h.pc b204796 rfl rfl
    have z : Changed r k root 0x20479d 1 ((0xffffffffffffffe4#64)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl)
    exact u.change z (rfl)

def i20479d : Site where
  pc := 0x20479d
  step := fun s => s.go 0x2047ae
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    exact u.keep (jump8 o h 0xf b20479d (by decide))

def i20479f : Site where
  pc := 0x20479f
  step := fun s => s.set 0x2047a6 0 ((0xfffffffffffffffe#64))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x2047a6
      (mov_r64_imm32_effect_step 0x20479f 0x48 0xc0 (by decide) (by decide) (by decide) 0xfffffffe)
      (mov_r64_imm32_effect_exact 0x20479f 0x48 0xc0 (by decide) (by decide) (by decide) 0xfffffffe)
      h.pc b20479f rfl rfl
    have z : Changed r k root 0x2047a6 0 ((0xfffffffffffffffe#64)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl)
    exact u.change z (rfl)

def i2047a6 : Site where
  pc := 0x2047a6
  step := fun s => s.go 0x20462d
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    exact u.keep (jump32 o h 0xfffffe82 b2047a6 (by decide))

def i2047ab : Site where
  pc := 0x2047ab
  step := fun s => s.set 0x2047ae 1 ((s.g 0))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x2047ae
      (mov_r64_r64_effect_step 0x2047ab 0x48 0xc1 (by decide) (by decide))
      (mov_r64_r64_effect_exact 0x2047ab 0x48 0xc1 (by decide) (by decide))
      h.pc b2047ab rfl rfl
    have z : Changed r k root 0x2047ae 1 ((reg (stage r k) 0)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i2047ae : Site where
  pc := 0x2047ae
  step := fun s => s.set 0x2047b1 0 ((s.g 1))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x2047b1
      (mov_r64_r64_effect_step 0x2047ae 0x48 0xc8 (by decide) (by decide))
      (mov_r64_r64_effect_exact 0x2047ae 0x48 0xc8 (by decide) (by decide))
      h.pc b2047ae rfl rfl
    have z : Changed r k root 0x2047b1 0 ((reg (stage r k) 1)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i2047b1 : Site where
  pc := 0x2047b1
  step := fun s => s.set 0x2047b5 0 (BitVec.sshiftRight (s.g 0) 63)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x2047b5
      (sar_r64_imm8_effect_step 0x2047b1 0x48 0xf8 0x3f (by decide) (by decide) (by decide))
      (sar_r64_imm8_effect_exact 0x2047b1 0x48 0xf8 0x3f (by decide) (by decide) (by decide))
      h.pc b2047b1 rfl rfl
    have z : Changed r k root 0x2047b5 0 (BitVec.sshiftRight (reg (stage r k) 0) 63) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i2047b5 : Site where
  pc := 0x2047b5
  step := fun s => s.set 0x2047b8 0 ((s.g 0) &&& (s.g 1))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x2047b8
      (and_r64_r64_effect_step 0x2047b5 0x48 0xc8 (by decide) (by decide))
      (and_r64_r64_effect_exact 0x2047b5 0x48 0xc8 (by decide) (by decide))
      h.pc b2047b5 rfl rfl
    have z : Changed r k root 0x2047b8 0 ((reg (stage r k) 0) &&& (reg (stage r k) 1)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs,u.regs])

def i2047b8 : Site where
  pc := 0x2047b8
  step := fun s => s.go 0x20462d
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    exact u.keep (jump32 o h 0xfffffe70 b2047b8 (by decide))

def i206ff0 : Site where
  pc := 0x206ff0
  step := fun s => s.push 0x206ff1 (s.g 5)
  guard := fun s P => StackSlot s P
  sound := by
    intro r k root P s o h map u g
    exact u.push g (Low.push o h (by rw [u.regs]) (u.cell g.cell) 0x55 (by unfold PushOpcode; decide) b206ff0) (u.regs _)

def i206ff1 : Site where
  pc := 0x206ff1
  step := fun s => s.set 0x206ff4 5 ((s.g 4))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x206ff4
      (mov_r64_r64_effect_step 0x206ff1 0x48 0xe5 (by decide) (by decide))
      (mov_r64_r64_effect_exact 0x206ff1 0x48 0xe5 (by decide) (by decide))
      h.pc b206ff1 rfl rfl
    have z : Changed r k root 0x206ff4 5 ((reg (stage r k) 4)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 5,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i206ff4 : Site where
  pc := 0x206ff4
  step := fun s => s.set 0x206ff6 0 ((((s.g 0).setWidth 32) ^^^ ((s.g 0).setWidth 32)).setWidth 64)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x206ff6
      (xor_r32_r32_effect_step 0x206ff4 0xc0 (by decide))
      (xor_r32_r32_effect_exact 0x206ff4 0xc0 (by decide))
      h.pc b206ff4 rfl rfl
    have z : Changed r k root 0x206ff6 0 ((((reg (stage r k) 0).setWidth 32) ^^^ ((reg (stage r k) 0).setWidth 32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i206ff6 : Site where
  pc := 0x206ff6
  step := fun s => (s.go 0x206ff9).signal 4 ((((s.g 6) &&& (s.g 6)) == 0))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x206ff9
      (test_r64_r64_effect_step 0x206ff6 0x48 0xf6 (by decide) (by decide))
      (test_r64_r64_effect_exact 0x206ff6 0x48 0xf6 (by decide) (by decide))
      h.pc b206ff6 rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    have f : (flags t).ZF = (((reg (stage r k) 6) &&& (reg (stage r k) 6)) == 0) := e.flags.2.2.2.1
    refine signal (u.keep z) ?_
    rw [cc,(Fetched.result edge o).next o]
    change (flags t).ZF = _
    rw [f]
    exact (by rw [u.regs])

def i206ff9 : Site where
  pc := 0x206ff9
  step := fun s => s.go (if s.bit then 0x207011 else 0x206ffb)
  guard := fun s _ => s.test = 4
  sound := by
    intro r k root P s o h map u g
    exact u.keep (cond8 o h 4 0x16 s.bit (u.cond g (by decide)) b206ff9 (by decide))

def i206ffb : Site where
  pc := 0x206ffb
  step := fun s => s.go 0x207000
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x207000
      (nop_m_effect_step 0x206ffb [] (by simp [NopPrefix] <;> decide) (by decide) (.sib 0 (some 0) 0 (.d8 0x0)) (by decide) (by decide) (by decide))
      (nop_m_effect_exact 0x206ffb [] (by simp [NopPrefix] <;> decide) (by decide) (.sib 0 (some 0) 0 (.d8 0x0)) (by decide) (by decide) (by decide))
      h.pc b206ffb rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    exact u.keep z

def i207000 : Site where
  pc := 0x207000
  step := fun s => (s.go 0x207004).signal 4 (condHolds 4 (cmpSpec (memLoad s.ram (s.g 7 + (s.g 0 <<< 0) + 0x0) 8) (0x0#8)))
  guard := fun s _ => Readable s (s.g 7 + (s.g 0 <<< 0) + 0x0) 1
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.sib 7 (some 0) 0 .none).addr (stage r k) 0x207004 = s.g 7 + (s.g 0 <<< 0) + 0x0 := by
      change reg (stage r k) 7 + (reg (stage r k) 0 <<< 0) + 0x0 = _
      exact (by rw [u.regs,u.regs])
    have rd := (u.backed g).busData
    rw [←addr] at rd
    obtain ⟨t,edge,e⟩ := plain h 0x207004
      (cmp_m8_imm8_effect_step_data 0x207000 (.sib 7 (some 0) 0 .none) (by decide) (by decide) (by decide) 0x0)
      (cmp_m8_imm8_effect_exact_data 0x207000 (.sib 7 (some 0) 0 .none) (by decide) (by decide) (by decide) 0x0)
      ⟨h.pc,rd.limit,rd⟩ b207000 rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    have f : flags t = cmpSpec (memLoad (stage r k).external ((AddrMode.sib 7 (some 0) 0 .none).addr (stage r k) 0x207004) 8) (0x0#8) := exactFlags e.flags
    refine signal (u.keep z) ?_
    rw [cc,(Fetched.result edge o).next o]
    change condHolds 4 (flags t) = _
    rw [f]
    exact (by rw [Backed.load (n := 8) rd,stage_ram,addr,u.load 8 g])

def i207004 : Site where
  pc := 0x207004
  step := fun s => s.go (if s.bit then 0x207011 else 0x207006)
  guard := fun s _ => s.test = 4
  sound := by
    intro r k root P s o h map u g
    exact u.keep (cond8 o h 4 0xb s.bit (u.cond g (by decide)) b207004 (by decide))

def i207006 : Site where
  pc := 0x207006
  step := fun s => s.set 0x207009 0 ((s.g 0) + 1)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x207009
      (inc_r64_effect_step 0x207006 0x48 0xc0 (by decide) (by decide) (by decide))
      (inc_r64_effect_exact 0x207006 0x48 0xc0 (by decide) (by decide) (by decide))
      h.pc b207006 rfl rfl
    have z : Changed r k root 0x207009 0 ((reg (stage r k) 0) + 1) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i207009 : Site where
  pc := 0x207009
  step := fun s => (s.go 0x20700c).signal 4 (condHolds 4 (cmpSpec (s.g 6) (s.g 0)))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x20700c
      (cmp_r64_r64_effect_step 0x207009 0x48 0xc6 (by decide) (by decide))
      (cmp_r64_r64_effect_exact 0x207009 0x48 0xc6 (by decide) (by decide))
      h.pc b207009 rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    have f : flags t = cmpSpec (reg (stage r k) 6) (reg (stage r k) 0) := exactFlags e.flags
    refine signal (u.keep z) ?_
    rw [cc,(Fetched.result edge o).next o]
    change condHolds 4 (flags t) = _
    rw [f]
    exact (by rw [u.regs,u.regs])

def i20700c : Site where
  pc := 0x20700c
  step := fun s => s.go (if (!s.bit) then 0x207000 else 0x20700e)
  guard := fun s _ => s.test = 4
  sound := by
    intro r k root P s o h map u g
    exact u.keep (cond8 o h 5 0xf2 (!s.bit) (u.ne g) b20700c (by decide))

def i20700e : Site where
  pc := 0x20700e
  step := fun s => s.set 0x207011 0 ((s.g 6))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x207011
      (mov_r64_r64_effect_step 0x20700e 0x48 0xf0 (by decide) (by decide))
      (mov_r64_r64_effect_exact 0x20700e 0x48 0xf0 (by decide) (by decide))
      h.pc b20700e rfl rfl
    have z : Changed r k root 0x207011 0 ((reg (stage r k) 6)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i207011 : Site where
  pc := 0x207011
  step := fun s => s.pop 0x207012 5
  guard := fun s _ => Cell s.ram (s.g 4)
  sound := by
    intro r k root P s o h map u g
    exact u.pop (Low.pop o h (u.regs 4) (u.top g) 0x5d (by unfold PopOpcode; decide) (by decide) b207011)

def i207012 : Site where
  pc := 0x207012
  step := fun s => s.set (memLoad s.ram (s.g 4) 64) 4 (s.g 4 + 8)
  guard := fun s _ => Cell s.ram (s.g 4) ∧ (memLoad s.ram (s.g 4) 64).toNat < 2^32
  sound := by
    intro r k root P s o h map u g
    exact u.change (leave o h (u.regs 4) (u.top g.1) g.2 b207012) rfl

def i206ef0 : Site where
  pc := 0x206ef0
  step := fun s => s.push 0x206ef1 (s.g 5)
  guard := fun s P => StackSlot s P
  sound := by
    intro r k root P s o h map u g
    exact u.push g (Low.push o h (by rw [u.regs]) (u.cell g.cell) 0x55 (by unfold PushOpcode; decide) b206ef0) (u.regs _)

def i206ef1 : Site where
  pc := 0x206ef1
  step := fun s => s.set 0x206ef4 5 ((s.g 4))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x206ef4
      (mov_r64_r64_effect_step 0x206ef1 0x48 0xe5 (by decide) (by decide))
      (mov_r64_r64_effect_exact 0x206ef1 0x48 0xe5 (by decide) (by decide))
      h.pc b206ef1 rfl rfl
    have z : Changed r k root 0x206ef4 5 ((reg (stage r k) 4)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 5,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i206ef4 : Site where
  pc := 0x206ef4
  step := fun s => s.set 0x206ef7 0 ((s.g 7))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x206ef7
      (mov_r64_r64_effect_step 0x206ef4 0x48 0xf8 (by decide) (by decide))
      (mov_r64_r64_effect_exact 0x206ef4 0x48 0xf8 (by decide) (by decide))
      h.pc b206ef4 rfl rfl
    have z : Changed r k root 0x206ef7 0 ((reg (stage r k) 7)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i206ef7 : Site where
  pc := 0x206ef7
  step := fun s => (s.go 0x206efa).signal 4 ((((s.g 2) &&& (s.g 2)) == 0))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x206efa
      (test_r64_r64_effect_step 0x206ef7 0x48 0xd2 (by decide) (by decide))
      (test_r64_r64_effect_exact 0x206ef7 0x48 0xd2 (by decide) (by decide))
      h.pc b206ef7 rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    have f : (flags t).ZF = (((reg (stage r k) 2) &&& (reg (stage r k) 2)) == 0) := e.flags.2.2.2.1
    refine signal (u.keep z) ?_
    rw [cc,(Fetched.result edge o).next o]
    change (flags t).ZF = _
    rw [f]
    exact (by rw [u.regs])

def i206efa : Site where
  pc := 0x206efa
  step := fun s => s.go (if s.bit then 0x206f0c else 0x206efc)
  guard := fun s _ => s.test = 4
  sound := by
    intro r k root P s o h map u g
    exact u.keep (cond8 o h 4 0x10 s.bit (u.cond g (by decide)) b206efa (by decide))

def i206efc : Site where
  pc := 0x206efc
  step := fun s => s.set 0x206efe 1 ((((s.g 1).setWidth 32) ^^^ ((s.g 1).setWidth 32)).setWidth 64)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x206efe
      (xor_r32_r32_effect_step 0x206efc 0xc9 (by decide))
      (xor_r32_r32_effect_exact 0x206efc 0xc9 (by decide))
      h.pc b206efc rfl rfl
    have z : Changed r k root 0x206efe 1 ((((reg (stage r k) 1).setWidth 32) ^^^ ((reg (stage r k) 1).setWidth 32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 1,.flags,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i206efe : Site where
  pc := 0x206efe
  step := fun s => s.go 0x206f00
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    exact u.keep (Transfer.alignBytes o h b206efe)

def i206f00 : Site where
  pc := 0x206f00
  step := fun s => s.write 0x206f04 (s.g 0 + (s.g 1 <<< 0) + 0x0) ((s.g 6).setWidth 8)
  guard := fun s P => WritableBytes s (s.g 0 + (s.g 1 <<< 0) + 0x0) 1 P
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.sib 0 (some 1) 0 .none).addr (stage r k) 0x206f04 = s.g 0 + (s.g 1 <<< 0) + 0x0 := by
      change reg (stage r k) 0 + (reg (stage r k) 1 <<< 0) + 0x0 = _
      exact (by rw [u.regs,u.regs])
    have wr := u.writeOk g
    rw [←stage_ram,←addr] at wr
    obtain ⟨t,st⟩ := store h 0x206f04 ((reg (stage r k) 6).setWidth 8) wr
      (mov_m8_r8_rex_effect_step_data 0x206f00 0x40 (by decide) 6 (.sib 0 (some 1) 0 .none) (by decide) (by decide) (by decide))
      (mov_m8_r8_rex_effect_exact_data 0x206f00 0x40 (by decide) 6 (.sib 0 (some 1) 0 .none) (by decide) (by decide) (by decide))
      ⟨h.pc,wr.valid root⟩ b206f00 (by exact Lift.applyWrites_mem_external _ _ _) rfl
      (by intro j; simp [movM8R8Effect])
    rw [addr] at st
    exact u.store g o h.covered st (by rw [u.regs])

def i206f04 : Site where
  pc := 0x206f04
  step := fun s => s.set 0x206f07 1 ((s.g 1) + 1)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x206f07
      (inc_r64_effect_step 0x206f04 0x48 0xc1 (by decide) (by decide) (by decide))
      (inc_r64_effect_exact 0x206f04 0x48 0xc1 (by decide) (by decide) (by decide))
      h.pc b206f04 rfl rfl
    have z : Changed r k root 0x206f07 1 ((reg (stage r k) 1) + 1) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 1,.flags,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i206f07 : Site where
  pc := 0x206f07
  step := fun s => (s.go 0x206f0a).signal 4 (condHolds 4 (cmpSpec (s.g 2) (s.g 1)))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x206f0a
      (cmp_r64_r64_effect_step 0x206f07 0x48 0xca (by decide) (by decide))
      (cmp_r64_r64_effect_exact 0x206f07 0x48 0xca (by decide) (by decide))
      h.pc b206f07 rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    have f : flags t = cmpSpec (reg (stage r k) 2) (reg (stage r k) 1) := exactFlags e.flags
    refine signal (u.keep z) ?_
    rw [cc,(Fetched.result edge o).next o]
    change condHolds 4 (flags t) = _
    rw [f]
    exact (by rw [u.regs,u.regs])

def i206f0a : Site where
  pc := 0x206f0a
  step := fun s => s.go (if (!s.bit) then 0x206f00 else 0x206f0c)
  guard := fun s _ => s.test = 4
  sound := by
    intro r k root P s o h map u g
    exact u.keep (cond8 o h 5 0xf4 (!s.bit) (u.ne g) b206f0a (by decide))

def i206f0c : Site where
  pc := 0x206f0c
  step := fun s => s.pop 0x206f0d 5
  guard := fun s _ => Cell s.ram (s.g 4)
  sound := by
    intro r k root P s o h map u g
    exact u.pop (Low.pop o h (u.regs 4) (u.top g) 0x5d (by unfold PopOpcode; decide) (by decide) b206f0c)

def i206f0d : Site where
  pc := 0x206f0d
  step := fun s => s.set (memLoad s.ram (s.g 4) 64) 4 (s.g 4 + 8)
  guard := fun s _ => Cell s.ram (s.g 4) ∧ (memLoad s.ram (s.g 4) 64).toNat < 2^32
  sound := by
    intro r k root P s o h map u g
    exact u.change (leave o h (u.regs 4) (u.top g.1) g.2 b206f0d) rfl

def i206e60 : Site where
  pc := 0x206e60
  step := fun s => s.push 0x206e61 (s.g 5)
  guard := fun s P => StackSlot s P
  sound := by
    intro r k root P s o h map u g
    exact u.push g (Low.push o h (by rw [u.regs]) (u.cell g.cell) 0x55 (by unfold PushOpcode; decide) b206e60) (u.regs _)

def i206e61 : Site where
  pc := 0x206e61
  step := fun s => s.set 0x206e64 5 ((s.g 4))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x206e64
      (mov_r64_r64_effect_step 0x206e61 0x48 0xe5 (by decide) (by decide))
      (mov_r64_r64_effect_exact 0x206e61 0x48 0xe5 (by decide) (by decide))
      h.pc b206e61 rfl rfl
    have z : Changed r k root 0x206e64 5 ((reg (stage r k) 4)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 5,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i206e64 : Site where
  pc := 0x206e64
  step := fun s => s.set 0x206e67 0 ((s.g 7))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x206e67
      (mov_r64_r64_effect_step 0x206e64 0x48 0xf8 (by decide) (by decide))
      (mov_r64_r64_effect_exact 0x206e64 0x48 0xf8 (by decide) (by decide))
      h.pc b206e64 rfl rfl
    have z : Changed r k root 0x206e67 0 ((reg (stage r k) 7)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i206e67 : Site where
  pc := 0x206e67
  step := fun s => (s.go 0x206e6a).signal 4 ((((s.g 2) &&& (s.g 2)) == 0))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x206e6a
      (test_r64_r64_effect_step 0x206e67 0x48 0xd2 (by decide) (by decide))
      (test_r64_r64_effect_exact 0x206e67 0x48 0xd2 (by decide) (by decide))
      h.pc b206e67 rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    have f : (flags t).ZF = (((reg (stage r k) 2) &&& (reg (stage r k) 2)) == 0) := e.flags.2.2.2.1
    refine signal (u.keep z) ?_
    rw [cc,(Fetched.result edge o).next o]
    change (flags t).ZF = _
    rw [f]
    exact (by rw [u.regs])

def i206e6a : Site where
  pc := 0x206e6a
  step := fun s => s.go (if s.bit then 0x206e80 else 0x206e6c)
  guard := fun s _ => s.test = 4
  sound := by
    intro r k root P s o h map u g
    exact u.keep (cond8 o h 4 0x14 s.bit (u.cond g (by decide)) b206e6a (by decide))

def i206e6c : Site where
  pc := 0x206e6c
  step := fun s => s.set 0x206e6e 1 ((((s.g 1).setWidth 32) ^^^ ((s.g 1).setWidth 32)).setWidth 64)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x206e6e
      (xor_r32_r32_effect_step 0x206e6c 0xc9 (by decide))
      (xor_r32_r32_effect_exact 0x206e6c 0xc9 (by decide))
      h.pc b206e6c rfl rfl
    have z : Changed r k root 0x206e6e 1 ((((reg (stage r k) 1).setWidth 32) ^^^ ((reg (stage r k) 1).setWidth 32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 1,.flags,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i206e6e : Site where
  pc := 0x206e6e
  step := fun s => s.go 0x206e70
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    exact u.keep (Transfer.alignBytes o h b206e6e)

def i206e70 : Site where
  pc := 0x206e70
  step := fun s => s.set 0x206e74 7 (((memLoad s.ram (s.g 6 + (s.g 1 <<< 0) + 0x0) 8).setWidth 32).setWidth 64)
  guard := fun s _ => Readable s (s.g 6 + (s.g 1 <<< 0) + 0x0) 1
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.sib 6 (some 1) 0 .none).addr (stage r k) 0x206e74 = s.g 6 + (s.g 1 <<< 0) + 0x0 := by
      change reg (stage r k) 6 + (reg (stage r k) 1 <<< 0) + 0x0 = _
      exact (by rw [u.regs,u.regs])
    have rd := (u.backed g).busData
    rw [←addr] at rd
    obtain ⟨t,edge,e⟩ := plain h 0x206e74
      (movzx_r32_m8_effect_step_data 0x206e70 7 (.sib 6 (some 1) 0 .none) (by decide) (by decide) (by decide))
      (movzx_r32_m8_effect_exact_data 0x206e70 7 (.sib 6 (some 1) 0 .none) (by decide) (by decide) (by decide))
      ⟨h.pc,rd.limit,rd⟩ b206e70 rfl rfl
    have z : Changed r k root 0x206e74 7 (((memLoad (stage r k).external ((AddrMode.sib 6 (some 1) 0 .none).addr (stage r k) 0x206e74) 8).setWidth 32).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [Backed.load (n := 8) rd,stage_ram,addr,u.load 8 g])

def i206e74 : Site where
  pc := 0x206e74
  step := fun s => s.write 0x206e78 (s.g 0 + (s.g 1 <<< 0) + 0x0) ((s.g 7).setWidth 8)
  guard := fun s P => WritableBytes s (s.g 0 + (s.g 1 <<< 0) + 0x0) 1 P
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.sib 0 (some 1) 0 .none).addr (stage r k) 0x206e78 = s.g 0 + (s.g 1 <<< 0) + 0x0 := by
      change reg (stage r k) 0 + (reg (stage r k) 1 <<< 0) + 0x0 = _
      exact (by rw [u.regs,u.regs])
    have wr := u.writeOk g
    rw [←stage_ram,←addr] at wr
    obtain ⟨t,st⟩ := store h 0x206e78 ((reg (stage r k) 7).setWidth 8) wr
      (mov_m8_r8_rex_effect_step_data 0x206e74 0x40 (by decide) 7 (.sib 0 (some 1) 0 .none) (by decide) (by decide) (by decide))
      (mov_m8_r8_rex_effect_exact_data 0x206e74 0x40 (by decide) 7 (.sib 0 (some 1) 0 .none) (by decide) (by decide) (by decide))
      ⟨h.pc,wr.valid root⟩ b206e74 (by exact Lift.applyWrites_mem_external _ _ _) rfl
      (by intro j; simp [movM8R8Effect])
    rw [addr] at st
    exact u.store g o h.covered st (by rw [u.regs])

def i206e78 : Site where
  pc := 0x206e78
  step := fun s => s.set 0x206e7b 1 ((s.g 1) + 1)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x206e7b
      (inc_r64_effect_step 0x206e78 0x48 0xc1 (by decide) (by decide) (by decide))
      (inc_r64_effect_exact 0x206e78 0x48 0xc1 (by decide) (by decide) (by decide))
      h.pc b206e78 rfl rfl
    have z : Changed r k root 0x206e7b 1 ((reg (stage r k) 1) + 1) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 1,.flags,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i206e7b : Site where
  pc := 0x206e7b
  step := fun s => (s.go 0x206e7e).signal 4 (condHolds 4 (cmpSpec (s.g 2) (s.g 1)))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x206e7e
      (cmp_r64_r64_effect_step 0x206e7b 0x48 0xca (by decide) (by decide))
      (cmp_r64_r64_effect_exact 0x206e7b 0x48 0xca (by decide) (by decide))
      h.pc b206e7b rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    have f : flags t = cmpSpec (reg (stage r k) 2) (reg (stage r k) 1) := exactFlags e.flags
    refine signal (u.keep z) ?_
    rw [cc,(Fetched.result edge o).next o]
    change condHolds 4 (flags t) = _
    rw [f]
    exact (by rw [u.regs,u.regs])

def i206e7e : Site where
  pc := 0x206e7e
  step := fun s => s.go (if (!s.bit) then 0x206e70 else 0x206e80)
  guard := fun s _ => s.test = 4
  sound := by
    intro r k root P s o h map u g
    exact u.keep (cond8 o h 5 0xf0 (!s.bit) (u.ne g) b206e7e (by decide))

def i206e80 : Site where
  pc := 0x206e80
  step := fun s => s.pop 0x206e81 5
  guard := fun s _ => Cell s.ram (s.g 4)
  sound := by
    intro r k root P s o h map u g
    exact u.pop (Low.pop o h (u.regs 4) (u.top g) 0x5d (by unfold PopOpcode; decide) (by decide) b206e80)

def i206e81 : Site where
  pc := 0x206e81
  step := fun s => s.set (memLoad s.ram (s.g 4) 64) 4 (s.g 4 + 8)
  guard := fun s _ => Cell s.ram (s.g 4) ∧ (memLoad s.ram (s.g 4) 64).toNat < 2^32
  sound := by
    intro r k root P s o h map u g
    exact u.change (leave o h (u.regs 4) (u.top g.1) g.2 b206e81) rfl

def i2020e0 : Site where
  pc := 0x2020e0
  step := fun s => s.push 0x2020e1 (s.g 5)
  guard := fun s P => StackSlot s P
  sound := by
    intro r k root P s o h map u g
    exact u.push g (Low.push o h (by rw [u.regs]) (u.cell g.cell) 0x55 (by unfold PushOpcode; decide) b2020e0) (u.regs _)

def i2020e1 : Site where
  pc := 0x2020e1
  step := fun s => s.set 0x2020e4 5 ((s.g 4))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x2020e4
      (mov_r64_r64_effect_step 0x2020e1 0x48 0xe5 (by decide) (by decide))
      (mov_r64_r64_effect_exact 0x2020e1 0x48 0xe5 (by decide) (by decide))
      h.pc b2020e1 rfl rfl
    have z : Changed r k root 0x2020e4 5 ((reg (stage r k) 4)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 5,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i2020e4 : Site where
  pc := 0x2020e4
  step := fun s => s.set 0x2020eb 0 ((0xfffffffffffffff7#64))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x2020eb
      (mov_r64_imm32_effect_step 0x2020e4 0x48 0xc0 (by decide) (by decide) (by decide) 0xfffffff7)
      (mov_r64_imm32_effect_exact 0x2020e4 0x48 0xc0 (by decide) (by decide) (by decide) 0xfffffff7)
      h.pc b2020e4 rfl rfl
    have z : Changed r k root 0x2020eb 0 ((0xfffffffffffffff7#64)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl)
    exact u.change z (rfl)

def i2020eb : Site where
  pc := 0x2020eb
  step := fun s => (s.go 0x2020ef).signal 7 (condHolds 7 (cmpSpec (s.g 6) (0x1f#64)))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x2020ef
      (cmp_r64_imm8_effect_step 0x2020eb 0x48 0xfe 0x1f (by decide) (by decide) (by decide))
      (cmp_r64_imm8_effect_exact 0x2020eb 0x48 0xfe 0x1f (by decide) (by decide) (by decide))
      h.pc b2020eb rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    have f : flags t = cmpSpec (reg (stage r k) 6) (0x1f#64) := exactFlags e.flags
    refine signal (u.keep z) ?_
    rw [cc,(Fetched.result edge o).next o]
    change condHolds 7 (flags t) = _
    rw [f]
    exact (by rw [u.regs])

def i2020ef : Site where
  pc := 0x2020ef
  step := fun s => s.go (if s.bit then 0x202118 else 0x2020f1)
  guard := fun s _ => s.test = 7
  sound := by
    intro r k root P s o h map u g
    exact u.keep (cond8 o h 7 0x27 s.bit (u.cond g (by decide)) b2020ef (by decide))

def i2020f1 : Site where
  pc := 0x2020f1
  step := fun s => s.set 0x2020f9 1 (((memLoad s.ram (s.g 7 + (s.g 6 <<< 2) + 0x308) 16).setWidth 32).setWidth 64)
  guard := fun s _ => Readable s (s.g 7 + (s.g 6 <<< 2) + 0x308) 2
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.sib 7 (some 6) 2 (.d32 0x308)).addr (stage r k) 0x2020f9 = s.g 7 + (s.g 6 <<< 2) + 0x308 := by
      change reg (stage r k) 7 + (reg (stage r k) 6 <<< 2) + 0x308 = _
      exact (by rw [u.regs,u.regs])
    have rd := (u.backed g).busData
    rw [←addr] at rd
    obtain ⟨t,edge,e⟩ := plain h 0x2020f9
      (movzx_r32_m16_effect_step_data 0x2020f1 1 (.sib 7 (some 6) 2 (.d32 0x308)) (by decide) (by decide) (by decide))
      (movzx_r32_m16_effect_exact_data 0x2020f1 1 (.sib 7 (some 6) 2 (.d32 0x308)) (by decide) (by decide) (by decide))
      ⟨h.pc,rd.limit,rd⟩ b2020f1 rfl rfl
    have z : Changed r k root 0x2020f9 1 (((memLoad (stage r k).external ((AddrMode.sib 7 (some 6) 2 (.d32 0x308)).addr (stage r k) 0x2020f9) 16).setWidth 32).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [Backed.load (n := 16) rd,stage_ram,addr,u.load 16 g])

def i2020f9 : Site where
  pc := 0x2020f9
  step := fun s => s.set 0x2020ff 6 (((s.g 1 + 0xffffffffffffff7f).setWidth 32).setWidth 64)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x2020ff
      (lea_r32_effect_step 0x2020f9 6 (.base 1 (.d32 0xffffff7f)) (by decide) (by decide) (by decide))
      (lea_r32_effect_exact 0x2020f9 6 (.base 1 (.d32 0xffffff7f)) (by decide) (by decide) (by decide))
      h.pc b2020f9 rfl rfl
    have z : Changed r k root 0x2020ff 6 (((reg (stage r k) 1 + 0xffffffffffffff7f).setWidth 32).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i2020ff : Site where
  pc := 0x2020ff
  step := fun s => (s.go 0x202103).signal 2 (condHolds 2 (cmpSpec ((s.g 6).setWidth 16) (0xff80#16)))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x202103
      (cmp_r16_imm8_effect_step 0x2020ff 0xfe 0x80 (by decide) (by decide))
      (cmp_r16_imm8_effect_exact 0x2020ff 0xfe 0x80 (by decide) (by decide))
      h.pc b2020ff rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    have f : flags t = cmpSpec ((reg (stage r k) 6).setWidth 16) (0xff80#16) := exactFlags e.flags
    refine signal (u.keep z) ?_
    rw [cc,(Fetched.result edge o).next o]
    change condHolds 2 (flags t) = _
    rw [f]
    exact (by rw [u.regs])

def i202103 : Site where
  pc := 0x202103
  step := fun s => s.go (if s.bit then 0x202118 else 0x202105)
  guard := fun s _ => s.test = 2
  sound := by
    intro r k root P s o h map u g
    exact u.keep (cond8 o h 2 0x13 s.bit (u.cond g (by decide)) b202103 (by decide))

def i202105 : Site where
  pc := 0x202105
  step := fun s => s.set 0x202107 1 ((((s.g 1).setWidth 32) - 1).setWidth 64)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x202107
      (dec_r32_effect_step 0x202105 0xc9 (by decide) (by decide))
      (dec_r32_effect_exact 0x202105 0xc9 (by decide) (by decide))
      h.pc b202105 rfl rfl
    have z : Changed r k root 0x202107 1 ((((reg (stage r k) 1).setWidth 32) - 1).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 1,.flags,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i202107 : Site where
  pc := 0x202107
  step := fun s => s.set 0x20210b 0 ((s.g 1 + (s.g 1 <<< 1) + 0x0))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x20210b
      (lea_r64_effect_step 0x202107 0x48 (by decide) 0 (.sib 1 (some 1) 1 .none) (by decide) (by decide) (by decide))
      (lea_r64_effect_exact 0x202107 0x48 (by decide) 0 (.sib 1 (some 1) 1 .none) (by decide) (by decide) (by decide))
      h.pc b202107 rfl rfl
    have z : Changed r k root 0x20210b 0 ((reg (stage r k) 1 + (reg (stage r k) 1 <<< 1) + 0x0)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i20210b : Site where
  pc := 0x20210b
  step := fun s => s.set 0x202113 0 (((s.g 0 <<< 3) + 0x211d60))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x202113
      (lea_r64_effect_step 0x20210b 0x48 (by decide) 0 (.abs (some 0) 3 0x211d60) (by decide) (by decide) (by decide))
      (lea_r64_effect_exact 0x20210b 0x48 (by decide) 0 (.abs (some 0) 3 0x211d60) (by decide) (by decide) (by decide))
      h.pc b20210b rfl rfl
    have z : Changed r k root 0x202113 0 (((reg (stage r k) 0 <<< 3) + 0x211d60)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i202113 : Site where
  pc := 0x202113
  step := fun s => s.write 0x202116 (s.g 2 + 0x0) (s.g 0)
  guard := fun s P => WritableBytes s (s.g 2 + 0x0) 8 P
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 2 .none).addr (stage r k) 0x202116 = s.g 2 + 0x0 := by
      change reg (stage r k) 2 + 0x0 = _
      exact (by rw [u.regs])
    have wr := u.writeOk g
    rw [←stage_ram,←addr] at wr
    obtain ⟨t,st⟩ := store h 0x202116 (reg (stage r k) 0) wr
      (mov_m64_r64_effect_step_data 0x202113 0x48 (by decide) 0 (.base 2 .none) (by decide) (by decide) (by decide))
      (mov_m64_r64_effect_exact_data 0x202113 0x48 (by decide) 0 (.base 2 .none) (by decide) (by decide) (by decide))
      ⟨h.pc,wr.valid root⟩ b202113 (by exact Lift.applyWrites_mem_external _ _ _) rfl
      (by intro j; simp [movM64R64Effect])
    rw [addr] at st
    exact u.store g o h.covered st (by rw [u.regs])

def i202116 : Site where
  pc := 0x202116
  step := fun s => s.set 0x202118 0 ((((s.g 0).setWidth 32) ^^^ ((s.g 0).setWidth 32)).setWidth 64)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x202118
      (xor_r32_r32_effect_step 0x202116 0xc0 (by decide))
      (xor_r32_r32_effect_exact 0x202116 0xc0 (by decide))
      h.pc b202116 rfl rfl
    have z : Changed r k root 0x202118 0 ((((reg (stage r k) 0).setWidth 32) ^^^ ((reg (stage r k) 0).setWidth 32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i202118 : Site where
  pc := 0x202118
  step := fun s => s.pop 0x202119 5
  guard := fun s _ => Cell s.ram (s.g 4)
  sound := by
    intro r k root P s o h map u g
    exact u.pop (Low.pop o h (u.regs 4) (u.top g) 0x5d (by unfold PopOpcode; decide) (by decide) b202118)

def i202119 : Site where
  pc := 0x202119
  step := fun s => s.set (memLoad s.ram (s.g 4) 64) 4 (s.g 4 + 8)
  guard := fun s _ => Cell s.ram (s.g 4) ∧ (memLoad s.ram (s.g 4) 64).toNat < 2^32
  sound := by
    intro r k root P s o h map u g
    exact u.change (leave o h (u.regs 4) (u.top g.1) g.2 b202119) rfl

end Code

open Code

def UserByte (x : Word) := 2^32 ≤ x.toNat ∧ x.toNat < 2^38

def fsFlag (r : KernelRun) (k : Nat) := reg (stage r k) 7 + 0x2c4

structure Denied (r : KernelRun) (k : Nat) (root ret sp : Word) : Prop where
  result : SyscallResult r k (k+4) root ret sp eacces (fun _ => False)
  preserved : Preserved r k (k+4) .none

private theorem reject {p q : Word} (o : Ordinary r)
    (a : Retained r k root p) (b : Retained r (k+1) root q)
    (mov : Slice q [0x48,0xc7,0xc0,0xf3,0xff,0xff,0xff]) (end' : Slice (q+7) [0xc3])
    (ptr : reg (stage r k) 4 = sp) (cell : Contains (r.state k).cpu.external sp ret)
    (low : ret.toNat < 2^32) : Denied r k root ret sp := by
  have c : Changed r (k+2) root (q+7) 0 eacces :=
    Trap.mov64Imm32Step o b.dest 0x48 0xc0 (by decide) rfl rfl 0xfffffff3 mov
  have st := (a.still.trans b.still).trans c.still
  have d := leave o c.dest (by rw [c.other 4 (by decide),b.regs,a.regs,ptr] :
    reg (stage r (k+3)) 4 = sp) (cell.move st.frame) low end'
  have all := st.trans d.still
  refine ⟨⟨d.dest,d.val,(d.other 0 (by decide)).trans c.val,?_,.plain all⟩,
    preserve (sp := sp) (B := fun _ => False) (.plain all)⟩
  intro j cal ne
  have nz : j ≠ 0 := by
    rw [callee_saved_mem] at cal
    rcases cal with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  exact (d.other j ne).trans ((c.other j nz).trans ((b.regs j).trans (a.regs j)))

theorem sys_stat_denied (o : Ordinary r) (h : Reached r k root 0x204250)
    (ptr : reg (stage r k) 4 = sp) (cell : Contains (r.state k).cpu.external sp ret)
    (low : ret.toNat < 2^32) (rd : Backed (r.state k).cpu.external (fsFlag r k) 4)
    (no : memLoad (r.state k).cpu.external (fsFlag r k) 32 = 0) :
    Denied r k root ret sp := by
  obtain ⟨a,f⟩ := cmpMem32LowStep (a := fsFlag r k) o h (.base 7 (.d32 0x2c4)) (by decide) rfl rfl 0 b204250 rfl rd
  have flag : cc (stage r (k+1)) 4 = true := by rw [cc,f,no]; decide
  have b : Retained r (k+1) root 0x2042d2 :=
    cond8 o a.dest 4 0x79 true flag b204257 (by decide)
  exact reject o a b b2042d2 b2042d9 ptr cell low

theorem sys_chmod_denied (o : Ordinary r) (h : Reached r k root 0x204310)
    (ptr : reg (stage r k) 4 = sp) (cell : Contains (r.state k).cpu.external sp ret)
    (low : ret.toNat < 2^32) (rd : Backed (r.state k).cpu.external (fsFlag r k) 4)
    (no : memLoad (r.state k).cpu.external (fsFlag r k) 32 = 0) :
    Denied r k root ret sp := by
  obtain ⟨a,f⟩ := cmpMem32LowStep (a := fsFlag r k) o h (.base 7 (.d32 0x2c4)) (by decide) rfl rfl 0 b204310 rfl rd
  have flag : cc (stage r (k+1)) 4 = true := by rw [cc,f,no]; decide
  have b : Retained r (k+1) root 0x204350 :=
    cond8 o a.dest 4 0x37 true flag b204317 (by decide)
  exact reject o a b b204350 b204357 ptr cell low

theorem sys_getdents64_denied (o : Ordinary r) (h : Reached r k root 0x2043b0)
    (ptr : reg (stage r k) 4 = sp) (cell : Contains (r.state k).cpu.external sp ret)
    (low : ret.toNat < 2^32) (rd : Backed (r.state k).cpu.external (fsFlag r k) 4)
    (no : memLoad (r.state k).cpu.external (fsFlag r k) 32 = 0) :
    Denied r k root ret sp := by
  obtain ⟨a,f⟩ := cmpMem32LowStep (a := fsFlag r k) o h (.base 7 (.d32 0x2c4)) (by decide) rfl rfl 0 b2043b0 rfl rd
  have flag : cc (stage r (k+1)) 4 = true := by rw [cc,f,no]; decide
  have b : Retained r (k+1) root 0x204595 :=
    cond32 o a.dest 4 0x1d8 true flag b2043b7 (by decide)
  exact reject o a b b204595 b20459c ptr cell low

theorem sys_getcwd_denied (o : Ordinary r) (h : Reached r k root 0x204e80)
    (ptr : reg (stage r k) 4 = sp) (cell : Contains (r.state k).cpu.external sp ret)
    (low : ret.toNat < 2^32) (rd : Backed (r.state k).cpu.external (fsFlag r k) 4)
    (no : memLoad (r.state k).cpu.external (fsFlag r k) 32 = 0) :
    Denied r k root ret sp := by
  obtain ⟨a,f⟩ := cmpMem32LowStep (a := fsFlag r k) o h (.base 7 (.d32 0x2c4)) (by decide) rfl rfl 0 b204e80 rfl rd
  have flag : cc (stage r (k+1)) 4 = true := by rw [cc,f,no]; decide
  have b : Retained r (k+1) root 0x204f96 :=
    cond32 o a.dest 4 0x109 true flag b204e87 (by decide)
  exact reject o a b b204f96 b204f9d ptr cell low

theorem sys_mkdir_denied (o : Ordinary r) (h : Reached r k root 0x2045f0)
    (ptr : reg (stage r k) 4 = sp) (cell : Contains (r.state k).cpu.external sp ret)
    (low : ret.toNat < 2^32) (rd : Backed (r.state k).cpu.external (fsFlag r k) 4)
    (no : memLoad (r.state k).cpu.external (fsFlag r k) 32 = 0) :
    Denied r k root ret sp := by
  obtain ⟨a,f⟩ := cmpMem32LowStep (a := fsFlag r k) o h (.base 7 (.d32 0x2c4)) (by decide) rfl rfl 0 b2045f0 rfl rd
  have flag : cc (stage r (k+1)) 4 = true := by rw [cc,f,no]; decide
  have b : Retained r (k+1) root 0x20463c :=
    cond8 o a.dest 4 0x43 true flag b2045f7 (by decide)
  exact reject o a b b20463c b204643 ptr cell low

def chmodBits (old requested : BitVec 32) : BitVec 32 :=
  (requested &&& 0x1ff) ||| (0xf000 &&& old)

def modeAddr (r : KernelRun) (k : Nat) := reg (stage r k) 1 + 0x222af0

theorem chmod_write (o : Ordinary r) (h : Reached r k root 0x204381)
    (map : Direct.Mapped r k root) (ino : Fin 256)
    (addr : (modeAddr r k).toNat = nodeBase ino + 16)
    (field : LowArea (r.state k).cpu.external (modeAddr r k) 4) :
    Reached r (k+7) root 0x204347 ∧ reg (stage r (k+7)) 0 = 0 ∧
    memLoad (r.state (k+7)).cpu.external (modeAddr r k) 32 =
      chmodBits (memLoad (r.state k).cpu.external (modeAddr r k) 32) (lo (stage r k) 14) ∧
    Flow r k (k+7) (Edit.contains (.mode ino)) ∧ Preserved r k (k+7) (.mode ino) := by
  have a := beginSegment (Edit.contains (.mode ino)) h map
  have b := a.next o i204381 rfl trivial
  have c := b.next o i204386 rfl (areaRead field rfl)
  have d := c.next o i20438c rfl trivial
  have e := d.next o i204393 rfl trivial
  have w := e.next o i204396 rfl (areaWrite field rfl (by
    intro j hj
    change nodeBase ino + 16 ≤ (modeAddr r k + BitVec.ofNat 64 j).toNat ∧
      (modeAddr r k + BitVec.ofNat 64 j).toNat < nodeBase ino + 20
    rw [field.1.addr hj,addr]
    omega))
  have f := w.next o i20439d rfl trivial
  have g := f.next o i20439f rfl trivial
  refine ⟨g.reach,?_,?_,g.flow,preserve (sp := reg (stage r k) 4)
    (B := fun _ => False) (g.flow.allow fun _ m => .inr (.inr m))⟩
  · have eq := g.model.regs 0
    apply eq.trans
    let x := 0xf000#32 &&& memLoad (r.state k).cpu.external (modeAddr r k) 32
    change ((((x.setWidth 64).setWidth 32) ^^^ ((x.setWidth 64).setWidth 32)).setWidth 64) = 0
    simp
  · let m := (r.state k).cpu.external
    let old := memLoad m (modeAddr r k) 32
    let req := lo (stage r k) 14
    let v := (((((req &&& 0x1ff).setWidth 64).setWidth 32) |||
      (((0xf000#32 &&& old).setWidth 64).setWidth 32)).setWidth 64).setWidth 32
    have post (x : Word) (lt : x.toNat < 0x1600000) :
        (r.state (k+7)).cpu.external[x]? = (memStore m (modeAddr r k) v)[x]? :=
      g.model.mem x (.inl lt)
    have same : v = chmodBits old req := by
      unfold v
      rw [lo_of_setWidth64,lo_of_setWidth64,lo_of_setWidth64]
      rfl
    exact (memLoad_after_store_self post field.2 (by decide) (by decide)).trans same

def inodeUid (r : KernelRun) (k : Nat) := reg (stage r k) 1 + 0x222af4
def callerUid (r : KernelRun) (k : Nat) := reg (stage r k) 3 + 0x2bc

theorem chmod_owner (o : Ordinary r) (h : Reached r k root 0x20436c)
    (map : Direct.Mapped r k root)
    (owner : LowArea (r.state k).cpu.external (inodeUid r k) 4)
    (uid : LowArea (r.state k).cpu.external (callerUid r k) 4) :
    let m := (r.state k).cpu.external
    Reached r (k+4) root
      (if memLoad m (inodeUid r k) 32 = memLoad m (callerUid r k) 32 then 0x204381 else 0x204347) ∧
    reg (stage r (k+4)) 0 = 0xffffffffffffffff ∧
    reg (stage r (k+4)) 1 = reg (stage r k) 1 ∧
    reg (stage r (k+4)) 14 = reg (stage r k) 14 ∧ Flow r k (k+4) (fun _ => False) := by
  let m := (r.state k).cpu.external
  let x := memLoad m (inodeUid r k) 32
  let y := memLoad m (callerUid r k) 32
  have a := beginSegment (fun _ => False) h map
  have b := a.next o i20436c rfl (areaRead owner rfl)
  have c := b.next o i204372 rfl trivial
  have d := c.next o i204379 rfl (areaRead uid rfl)
  have e := d.next o i20437f rfl rfl
  refine ⟨e.dest ?_,e.model.regs 0,e.model.regs 1,e.model.regs 14,e.flow⟩
  change (if !(condHolds 4 (cmpSpec ((x.setWidth 64).setWidth 32) y)) then
    0x204347 else 0x204381) = (if x = y then 0x204381 else 0x204347)
  rw [lo_of_setWidth64,condHolds_4,cmpSpec_ZF]
  simp

def savedOfile (r : KernelRun) (k : Nat) := reg (stage r k) 5 + 0xffffffffffffffd0

def cwdStart (r : KernelRun) (k : Nat) :=
  memLoad (r.state k).cpu.external (reg (stage r k) 5 + 0xffffffffffffffc8) 64

variable {v : View} {n : Nat}

structure InodeField (m : Ram) (a : Word) (n : Nat) : Prop where
  bytes : Backed m a n
  endAddr : a.toNat + n ≤ 0x4292e0

structure FrameField (m : Ram) (a : Word) (n : Nat) (bp : Word) : Prop where
  bytes : Backed m a n
  lo : 0x1200000 ≤ a.toNat
  hi : a.toNat + n ≤ bp.toNat
  top : bp.toNat < 0x1600000

structure StatAreas (m : Ram) (off bp : Word) : Prop where
  number : InodeField m (off + 0x222ae0) 8
  size : InodeField m (off + 0x222ae8) 8
  mode : InodeField m (off + 0x222af0) 4
  uid : InodeField m (off + 0x222af4) 4
  devSlot : FrameField m (bp + 0xffffffffffffffc8) 8 bp
  inoSlot : FrameField m (bp + 0xffffffffffffffd0) 8 bp
  modeSlot : FrameField m (bp + 0xffffffffffffffd8) 4 bp
  uidSlot : FrameField m (bp + 0xffffffffffffffdc) 4 bp
  sizeSlot : FrameField m (bp + 0xffffffffffffffe0) 8 bp

def statImage (m : Ram) (off bp : Word) : Ram :=
  let mode := memLoad m (off + 0x222af0) 32
  let size := if mode &&& 0xf000#32 = 0x4000#32 then 0 else memLoad m (off + 0x222ae8) 64
  let t := memStore m (bp + 0xffffffffffffffc8) (1#64)
  let t := memStore t (bp + 0xffffffffffffffd0) (memLoad m (off + 0x222ae0) 64)
  let t := memStore t (bp + 0xffffffffffffffd8) mode
  let t := memStore t (bp + 0xffffffffffffffdc) (memLoad m (off + 0x222af4) 32)
  memStore t (bp + 0xffffffffffffffe0) size

structure StatReady (r : KernelRun) (k l : Nat) (root : Word) : Prop where
  callSite : Reached r l root 0x2042fd
  proc : reg (stage r l) 7 = reg (stage r k) 14
  toUser : reg (stage r l) 6 = reg (stage r k) 3
  buffer : reg (stage r l) 2 = reg (stage r k) 5 + 0xffffffffffffffc8
  size : reg (stage r l) 1 = 32
  frame : Flow r k l (StackPart (reg (stage r k) 5))
  bytes : ∀ x, Protected x → (r.state l).cpu.external[x]? =
    (statImage (r.state k).cpu.external (reg (stage r k) 0) (reg (stage r k) 5))[x]?

def dentStart (x : Word) := x + (x <<< 3) + 0x629980
def dentLen (x : Word) := x + (x <<< 3) + 0x629988
def dentType (x : Word) := x + (x <<< 3) + 0x62998a

theorem mkdir_existing {ino : Fin 256} (p : Preserved r k l (.allocate ino))
    (free : memLoad (r.state k).cpu.external (num (nodeBase ino)) 64 = 0)
    (old : Fin 256) (used : memLoad (r.state k).cpu.external (num (nodeBase old)) 64 ≠ 0)
    (x : Word) (low : nodeBase old ≤ x.toNat) (high : x.toNat < nodeBase old + 0x2068) :
    (r.state l).cpu.external[x]? = (r.state k).cpu.external[x]? := by
  have ne : old.val ≠ ino.val := fun eq => used (Fin.ext eq ▸ free)
  have := old.isLt
  have := ino.isLt
  unfold nodeBase at low high
  apply p.tables x ⟨by omega,by omega⟩
  simp only [Edit.contains,nodeBase]
  omega

end RamfsPath
end JobChannel.HTTPS.Agent.Low
