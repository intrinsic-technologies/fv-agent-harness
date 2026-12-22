import Harness.Proofs.TableAccess
import Harness.Proofs.RamfsSites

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
variable {r : KernelRun} {k l : Nat} {root ret sp p q a : Word} {P : Word → Prop}

namespace Code

def i205dbd : Site where
  pc := 0x205dbd
  step := fun s => s.push 0x205dbe (s.g 0)
  guard := fun s P => StackSlot s P
  sound := by
    intro r k root P s o h map u g
    exact u.push g (Low.push o h (by rw [u.regs]) (u.cell g.cell) 0x50 (by unfold PushOpcode; decide) b205dbd) (u.regs _)

def i205dbe : Site where
  pc := 0x205dbe
  step := fun s => s.write 0x205dc2 (s.g 5 + 0xffffffffffffffd0) (s.g 6)
  guard := fun s P => WritableBytes s (s.g 5 + 0xffffffffffffffd0) 8 P
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 5 (.d8 0xd0)).addr (stage r k) 0x205dc2 = s.g 5 + 0xffffffffffffffd0 := by
      change reg (stage r k) 5 + 0xffffffffffffffd0 = _
      exact (by rw [u.regs])
    have wr := u.writeOk g
    rw [←stage_ram,←addr] at wr
    obtain ⟨t,st⟩ := store h 0x205dc2 (reg (stage r k) 6) wr
      (mov_m64_r64_effect_step_data 0x205dbe 0x48 (by decide) 6 (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide))
      (mov_m64_r64_effect_exact_data 0x205dbe 0x48 (by decide) 6 (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide))
      ⟨h.pc,wr.valid root⟩ b205dbe (by exact Lift.applyWrites_mem_external _ _ _) rfl
      (by intro j; simp [movM64R64Effect])
    rw [addr] at st
    exact u.store g o h.covered st (by rw [u.regs])

def i205dc2 : Site where
  pc := 0x205dc2
  step := fun s => s.set 0x205dc9 0 ((0xffffffffffffffea#64))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x205dc9
      (mov_r64_imm32_effect_step 0x205dc2 0x48 0xc0 (by decide) (by decide) (by decide) 0xffffffea)
      (mov_r64_imm32_effect_exact 0x205dc2 0x48 0xc0 (by decide) (by decide) (by decide) 0xffffffea)
      h.pc b205dc2 rfl rfl
    have z : Changed r k root 0x205dc9 0 ((0xffffffffffffffea#64)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl)
    exact u.change z rfl

def i205dc9 : Site where
  pc := 0x205dc9
  step := fun s => (s.go 0x205dcc).signal 4 ((((s.g 1) &&& (s.g 1)) == 0))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x205dcc
      (test_r64_r64_effect_step 0x205dc9 0x48 0xc9 (by decide) (by decide))
      (test_r64_r64_effect_exact 0x205dc9 0x48 0xc9 (by decide) (by decide))
      h.pc b205dc9 rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    refine signal (u.keep z) ?_
    rw [cc,(Fetched.result edge o).next o]
    have f : (flags t).ZF = (((reg (stage r k) 1) &&& (reg (stage r k) 1)) == 0) := e.flags.2.2.2.1
    change (flags t).ZF = _
    rw [f]
    exact (by rw [u.regs])

def i205dcc : Site where
  pc := 0x205dcc
  step := fun s => s.go (if s.bit then 0x205e64 else 0x205dd2)
  guard := fun s _ => s.test = 4
  sound := by
    intro r k root P s o h map u g
    exact u.keep (cond32 o h 4 0x92 s.bit (u.cond g (by decide)) b205dcc (by decide))

def i205dd2 : Site where
  pc := 0x205dd2
  step := fun s => s.set 0x205dd5 14 ((s.g 1))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x205dd5
      (mov_r64_r64_effect_step 0x205dd2 0x49 0xce (by decide) (by decide))
      (mov_r64_r64_effect_exact 0x205dd2 0x49 0xce (by decide) (by decide))
      h.pc b205dd2 rfl rfl
    have z : Changed r k root 0x205dd5 14 ((reg (stage r k) 1)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 14,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i205dd5 : Site where
  pc := 0x205dd5
  step := fun s => s.set 0x205dd8 15 ((s.g 2))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x205dd8
      (mov_r64_r64_effect_step 0x205dd5 0x49 0xd7 (by decide) (by decide))
      (mov_r64_r64_effect_exact 0x205dd5 0x49 0xd7 (by decide) (by decide))
      h.pc b205dd5 rfl rfl
    have z : Changed r k root 0x205dd8 15 ((reg (stage r k) 2)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 15,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i205dd8 : Site where
  pc := 0x205dd8
  step := fun s => s.set 0x205ddd 0 (((0x20d210#32)).setWidth 64)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x205ddd
      (mov_r32_imm32_effect_step 0x205dd8 0xb8 (by unfold MovImmOpcode; decide) 0x20d210)
      (mov_r32_imm32_effect_exact 0x205dd8 0xb8 (by unfold MovImmOpcode; decide) 0x20d210)
      h.pc b205dd8 rfl rfl
    have z : Changed r k root 0x205ddd 0 (((0x20d210#32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl)
    exact u.change z rfl

def i205ddd : Site where
  pc := 0x205ddd
  step := fun s => s.set 0x205de0 7 ((s.g 7) - (s.g 0))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x205de0
      (sub_r64_r64_effect_step 0x205ddd 0x48 0xc7 (by decide) (by decide))
      (sub_r64_r64_effect_exact 0x205ddd 0x48 0xc7 (by decide) (by decide))
      h.pc b205ddd rfl rfl
    have z : Changed r k root 0x205de0 7 ((reg (stage r k) 7) - (reg (stage r k) 0)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 7,.flags,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs,u.regs])

def i205de0 : Site where
  pc := 0x205de0
  step := fun s => s.set 0x205de4 7 ((s.g 7) >>> 4)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x205de4
      (shr_r64_imm8_effect_step 0x205de0 0x48 0xef 0x4 (by decide) (by decide) (by decide))
      (shr_r64_imm8_effect_exact 0x205de0 0x48 0xef 0x4 (by decide) (by decide) (by decide))
      h.pc b205de0 rfl rfl
    have z : Changed r k root 0x205de4 7 ((reg (stage r k) 7) >>> 4) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 7,.flags,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i205de4 : Site where
  pc := 0x205de4
  step := fun s => s.set 0x205deb 13 ((BitVec.ofInt 32 (((s.g 7).setWidth 32).toInt * (0xb823ee09#32).toInt)).setWidth 64)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x205deb
      (imul_r32_r32_imm32_rex_effect_step 0x205de4 0x44 (by decide) 0xef (by decide) 0xb823ee09)
      (imul_r32_r32_imm32_rex_effect_exact 0x205de4 0x44 (by decide) 0xef (by decide) 0xb823ee09)
      h.pc b205de4 rfl rfl
    have z : Changed r k root 0x205deb 13 ((BitVec.ofInt 32 (((reg (stage r k) 7).setWidth 32).toInt * (0xb823ee09#32).toInt)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 13,.flags,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i205deb : Site where
  pc := 0x205deb
  step := fun s => s.set 0x205ded 3 ((((s.g 3).setWidth 32) ^^^ ((s.g 3).setWidth 32)).setWidth 64)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x205ded
      (xor_r32_r32_effect_step 0x205deb 0xdb (by decide))
      (xor_r32_r32_effect_exact 0x205deb 0xdb (by decide))
      h.pc b205deb rfl rfl
    have z : Changed r k root 0x205ded 3 ((((reg (stage r k) 3).setWidth 32) ^^^ ((reg (stage r k) 3).setWidth 32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 3,.flags,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i205ded : Site where
  pc := 0x205ded
  step := fun s => s.go 0x205df0
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x205df0
      (nop_m_effect_step 0x205ded [] (by simp [NopPrefix] <;> decide) (by decide) (.base 0 .none) (by decide) (by decide) (by decide))
      (nop_m_effect_exact 0x205ded [] (by simp [NopPrefix] <;> decide) (by decide) (.base 0 .none) (by decide) (by decide) (by decide))
      h.pc b205ded rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    exact u.keep z

def i205df0 : Site where
  pc := 0x205df0
  step := fun s => s.set 0x205df4 6 (s.g 15 + (s.g 3 <<< 0) + 0x0)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x205df4
      (lea_r64_effect_step 0x205df0 0x49 (by decide) 6 (.sib 15 (some 3) 0 .none) (by decide) (by decide) (by decide))
      (lea_r64_effect_exact 0x205df0 0x49 (by decide) 6 (.sib 15 (some 3) 0 .none) (by decide) (by decide) (by decide))
      h.pc b205df0 rfl rfl
    have z : Changed r k root 0x205df4 6 (reg (stage r k) 15 + (reg (stage r k) 3 <<< 0) + 0x0) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs,u.regs])

def i205df4 : Site where
  pc := 0x205df4
  step := fun s => s.set 0x205df7 7 ((((s.g 13).setWidth 32)).setWidth 64)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x205df7
      (mov_r32_r32_rex_effect_step 0x205df4 0x44 0xef (by decide) (by decide))
      (mov_r32_r32_rex_effect_exact 0x205df4 0x44 0xef (by decide) (by decide))
      h.pc b205df4 rfl rfl
    have z : Changed r k root 0x205df7 7 ((((reg (stage r k) 13).setWidth 32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i205df7 : Site where
  pc := 0x205df7
  step := fun s => s.push 0x207b90 0x205dfc
  guard := fun s P => StackSlot s P
  sound := by
    intro r k root P s o h map u g
    exact u.push g (call o h (by rw [u.regs]) (u.cell g.cell) 0x1d94 b205df7 (by decide)) rfl

def i205dfc : Site where
  pc := 0x205dfc
  step := fun s => (s.go 0x205dff).signal 4 ((((s.g 0) &&& (s.g 0)) == 0))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x205dff
      (test_r64_r64_effect_step 0x205dfc 0x48 0xc0 (by decide) (by decide))
      (test_r64_r64_effect_exact 0x205dfc 0x48 0xc0 (by decide) (by decide))
      h.pc b205dfc rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    refine signal (u.keep z) ?_
    rw [cc,(Fetched.result edge o).next o]
    have f : (flags t).ZF = (((reg (stage r k) 0) &&& (reg (stage r k) 0)) == 0) := e.flags.2.2.2.1
    change (flags t).ZF = _
    rw [f]
    exact (by rw [u.regs])

def i205dff : Site where
  pc := 0x205dff
  step := fun s => s.go (if s.bit then 0x205e40 else 0x205e01)
  guard := fun s _ => s.test = 4
  sound := by
    intro r k root P s o h map u g
    exact u.keep (cond8 o h 4 0x3f s.bit (u.cond g (by decide)) b205dff (by decide))

def i205e01 : Site where
  pc := 0x205e01
  step := fun s => s.set 0x205e04 1 ((s.g 0))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x205e04
      (mov_r64_r64_effect_step 0x205e01 0x48 0xc1 (by decide) (by decide))
      (mov_r64_r64_effect_exact 0x205e01 0x48 0xc1 (by decide) (by decide))
      h.pc b205e01 rfl rfl
    have z : Changed r k root 0x205e04 1 ((reg (stage r k) 0)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i205e04 : Site where
  pc := 0x205e04
  step := fun s => s.set 0x205e08 1 ((s.g 1) >>> 32)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x205e08
      (shr_r64_imm8_effect_step 0x205e04 0x48 0xe9 0x20 (by decide) (by decide) (by decide))
      (shr_r64_imm8_effect_exact 0x205e04 0x48 0xe9 0x20 (by decide) (by decide) (by decide))
      h.pc b205e04 rfl rfl
    have z : Changed r k root 0x205e08 1 ((reg (stage r k) 1) >>> 32) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 1,.flags,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i205e08 : Site where
  pc := 0x205e08
  step := fun s => s.set 0x205e12 2 ((0xffff800000000000#64))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x205e12
      (mov_r64_imm64_effect_step 0x205e08 0x48 0xba (by decide) (by unfold MovImmOpcode; decide) 0xffff800000000000)
      (mov_r64_imm64_effect_exact 0x205e08 0x48 0xba (by decide) (by unfold MovImmOpcode; decide) 0xffff800000000000)
      h.pc b205e08 rfl rfl
    have z : Changed r k root 0x205e12 2 ((0xffff800000000000#64)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl)
    exact u.change z rfl

def i205e12 : Site where
  pc := 0x205e12
  step := fun s => s.set 0x205e15 2 ((s.g 2) + (s.g 0))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x205e15
      (add_r64_r64_effect_step 0x205e12 0x48 0xc2 (by decide) (by decide))
      (add_r64_r64_effect_exact 0x205e12 0x48 0xc2 (by decide) (by decide))
      h.pc b205e12 rfl rfl
    have z : Changed r k root 0x205e15 2 ((reg (stage r k) 2) + (reg (stage r k) 0)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 2,.flags,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs,u.regs])

def i205e15 : Site where
  pc := 0x205e15
  step := fun s => (s.go 0x205e18).signal 4 ((((s.g 1) &&& (s.g 1)) == 0))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x205e18
      (test_r64_r64_effect_step 0x205e15 0x48 0xc9 (by decide) (by decide))
      (test_r64_r64_effect_exact 0x205e15 0x48 0xc9 (by decide) (by decide))
      h.pc b205e15 rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    refine signal (u.keep z) ?_
    rw [cc,(Fetched.result edge o).next o]
    have f : (flags t).ZF = (((reg (stage r k) 1) &&& (reg (stage r k) 1)) == 0) := e.flags.2.2.2.1
    change (flags t).ZF = _
    rw [f]
    exact (by rw [u.regs])

def i205e18 : Site where
  pc := 0x205e18
  step := fun s => s.set 0x205e1c 2 (if s.bit then (s.g 0) else (s.g 2))
  guard := fun s _ => s.test = 4
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x205e1c
      (cmov_r64_r64_effect_step 0x205e18 4 0x48 (by decide) 0xd0 (by decide) s.bit)
      (cmov_r64_r64_effect_exact 0x205e18 4 0x48 (by decide) 0xd0 (by decide) s.bit)
      ⟨h.pc,(u.cond g (by decide))⟩ b205e18 rfl rfl
    have z : Changed r k root 0x205e1c 2 (if s.bit then (reg (stage r k) 0) else (reg (stage r k) 2)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs,u.regs])

def i205e1c : Site where
  pc := 0x205e1c
  step := fun s => s.set 0x205e1f 1 ((memLoad s.ram (s.g 2 - Direct.directOffset) 8).setWidth 64)
  guard := fun s _ => Direct.Upper s.ram (s.g 2 - Direct.directOffset)
  sound := by
    intro r k root P s o h map u g
    have e := loadChar o h map (u.upper g) (by rw [u.regs,BitVec.sub_add_cancel])
    exact u.change e (by rw [u.highRead g])

def i205e1f : Site where
  pc := 0x205e1f
  step := fun s => s.set 0x205e23 0 ((memLoad s.ram (s.g 5 + 0xffffffffffffffd0) 64))
  guard := fun s _ => Readable s (s.g 5 + 0xffffffffffffffd0) 8
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 5 (.d8 0xd0)).addr (stage r k) 0x205e23 = s.g 5 + 0xffffffffffffffd0 := by
      change reg (stage r k) 5 + 0xffffffffffffffd0 = _
      exact (by rw [u.regs])
    have rd := (u.backed g).busData
    rw [←addr] at rd
    obtain ⟨t,edge,e⟩ := plain h 0x205e23
      (mov_r64_m64_effect_step_data 0x205e1f 0x48 (by decide) 0 (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide))
      (mov_r64_m64_effect_exact_data 0x205e1f 0x48 (by decide) 0 (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide))
      ⟨h.pc,rd.limit,rd⟩ b205e1f rfl rfl
    have z : Changed r k root 0x205e23 0 ((memLoad (stage r k).external ((AddrMode.base 5 (.d8 0xd0)).addr (stage r k) 0x205e23) 64)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [Backed.load (n := 64) rd,stage_ram,addr,u.load 64 g])

def i205e23 : Site where
  pc := 0x205e23
  step := fun s => s.write 0x205e26 (s.g 0 + (s.g 3 <<< 0) + 0x0) ((s.g 1).setWidth 8)
  guard := fun s P => WritableBytes s (s.g 0 + (s.g 3 <<< 0) + 0x0) 1 P
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.sib 0 (some 3) 0 .none).addr (stage r k) 0x205e26 = s.g 0 + (s.g 3 <<< 0) + 0x0 := by
      change reg (stage r k) 0 + (reg (stage r k) 3 <<< 0) + 0x0 = _
      exact (by rw [u.regs,u.regs])
    have wr := u.writeOk g
    rw [←stage_ram,←addr] at wr
    obtain ⟨t,st⟩ := store h 0x205e26 ((reg (stage r k) 1).setWidth 8) wr
      (mov_m8_r8_effect_step_data 0x205e23 1 (by decide) (.sib 0 (some 3) 0 .none) (by decide) (by decide) (by decide))
      (mov_m8_r8_effect_exact_data 0x205e23 1 (by decide) (.sib 0 (some 3) 0 .none) (by decide) (by decide) (by decide))
      ⟨h.pc,wr.valid root⟩ b205e23 (by exact Lift.applyWrites_mem_external _ _ _) rfl
      (by intro j; simp [movM8R8Effect])
    rw [addr] at st
    exact u.store g o h.covered st (by rw [u.regs])

def i205e26 : Site where
  pc := 0x205e26
  step := fun s => s.set 0x205e28 0 ((((s.g 0).setWidth 32) ^^^ ((s.g 0).setWidth 32)).setWidth 64)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x205e28
      (xor_r32_r32_effect_step 0x205e26 0xc0 (by decide))
      (xor_r32_r32_effect_exact 0x205e26 0xc0 (by decide))
      h.pc b205e26 rfl rfl
    have z : Changed r k root 0x205e28 0 ((((reg (stage r k) 0).setWidth 32) ^^^ ((reg (stage r k) 0).setWidth 32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i205e28 : Site where
  pc := 0x205e28
  step := fun s => (s.go 0x205e2a).signal 4 (((((s.g 1).setWidth 8) &&& ((s.g 1).setWidth 8)) == 0))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x205e2a
      (test_r8_r8_effect_step 0x205e28 0xc9 (by decide) (by decide) (by decide))
      (test_r8_r8_effect_exact 0x205e28 0xc9 (by decide) (by decide) (by decide))
      h.pc b205e28 rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    refine signal (u.keep z) ?_
    rw [cc,(Fetched.result edge o).next o]
    have f : (flags t).ZF = ((((reg (stage r k) 1).setWidth 8) &&& ((reg (stage r k) 1).setWidth 8)) == 0) := e.flags.2.2.2.1
    change (flags t).ZF = _
    rw [f]
    exact (by rw [u.regs])

def i205e2a : Site where
  pc := 0x205e2a
  step := fun s => (s.set 0x205e2d 0 (mergeGPR 8 (if s.bit then 1#8 else 0#8) (s.g 0))).signal s.test s.bit
  guard := fun s _ => s.test = 4
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x205e2d
      (setcc_r8_effect_step 0x205e2a 4 0xc0 (by decide) (by decide) s.bit)
      (setcc_r8_effect_exact 0x205e2a 4 0xc0 (by decide) (by decide) s.bit)
      ⟨h.pc,(u.cond g (by decide))⟩ b205e2a rfl rfl
    have z : Changed r k root 0x205e2d 0 (mergeGPR 8 (if s.bit then 1#8 else 0#8) (reg (stage r k) 0)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl)
    refine carry u (u.change z (by rw [u.regs])) ?_
    rw [(Fetched.result edge o).next o]
    exact e.agrees.agree .flags (by simp) rfl

def i205e2d : Site where
  pc := 0x205e2d
  step := fun s => s.set 0x205e31 12 (if s.bit then (s.g 3) else (s.g 12))
  guard := fun s _ => s.test = 4
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x205e31
      (cmov_r64_r64_effect_step 0x205e2d 4 0x4c (by decide) 0xe3 (by decide) s.bit)
      (cmov_r64_r64_effect_exact 0x205e2d 4 0x4c (by decide) 0xe3 (by decide) s.bit)
      ⟨h.pc,(u.cond g (by decide))⟩ b205e2d rfl rfl
    have z : Changed r k root 0x205e31 12 (if s.bit then (reg (stage r k) 3) else (reg (stage r k) 12)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 12,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs,u.regs])

def i205e31 : Site where
  pc := 0x205e31
  step := fun s => (s.go 0x205e33).signal 4 (((((s.g 0).setWidth 32) &&& ((s.g 0).setWidth 32)) == 0))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x205e33
      (test_r32_r32_effect_step 0x205e31 0xc0 (by decide))
      (test_r32_r32_effect_exact 0x205e31 0xc0 (by decide))
      h.pc b205e31 rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    refine signal (u.keep z) ?_
    rw [cc,(Fetched.result edge o).next o]
    have f : (flags t).ZF = ((((reg (stage r k) 0).setWidth 32) &&& ((reg (stage r k) 0).setWidth 32)) == 0) := e.flags.2.2.2.1
    change (flags t).ZF = _
    rw [f]
    exact (by rw [u.regs])

def i205e33 : Site where
  pc := 0x205e33
  step := fun s => s.go (if s.bit then 0x205e50 else 0x205e35)
  guard := fun s _ => s.test = 4
  sound := by
    intro r k root P s o h map u g
    exact u.keep (cond8 o h 4 0x1b s.bit (u.cond g (by decide)) b205e33 (by decide))

def i205e35 : Site where
  pc := 0x205e35
  step := fun s => s.go 0x205e61
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    exact u.keep (jump8 o h 0x2a b205e35 (by decide))

def i205e40 : Site where
  pc := 0x205e40
  step := fun s => s.set 0x205e47 12 ((0xfffffffffffffff2#64))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x205e47
      (mov_r64_imm32_effect_step 0x205e40 0x49 0xc4 (by decide) (by decide) (by decide) 0xfffffff2)
      (mov_r64_imm32_effect_exact 0x205e40 0x49 0xc4 (by decide) (by decide) (by decide) 0xfffffff2)
      h.pc b205e40 rfl rfl
    have z : Changed r k root 0x205e47 12 ((0xfffffffffffffff2#64)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 12,.rip]; simp; exact ne) rfl)
    exact u.change z rfl

def i205e47 : Site where
  pc := 0x205e47
  step := fun s => s.set 0x205e4c 0 (((0x1#32)).setWidth 64)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x205e4c
      (mov_r32_imm32_effect_step 0x205e47 0xb8 (by unfold MovImmOpcode; decide) 0x1)
      (mov_r32_imm32_effect_exact 0x205e47 0xb8 (by unfold MovImmOpcode; decide) 0x1)
      h.pc b205e47 rfl rfl
    have z : Changed r k root 0x205e4c 0 (((0x1#32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl)
    exact u.change z rfl

def i205e4c : Site where
  pc := 0x205e4c
  step := fun s => (s.go 0x205e4e).signal 4 (((((s.g 0).setWidth 32) &&& ((s.g 0).setWidth 32)) == 0))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x205e4e
      (test_r32_r32_effect_step 0x205e4c 0xc0 (by decide))
      (test_r32_r32_effect_exact 0x205e4c 0xc0 (by decide))
      h.pc b205e4c rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    refine signal (u.keep z) ?_
    rw [cc,(Fetched.result edge o).next o]
    have f : (flags t).ZF = ((((reg (stage r k) 0).setWidth 32) &&& ((reg (stage r k) 0).setWidth 32)) == 0) := e.flags.2.2.2.1
    change (flags t).ZF = _
    rw [f]
    exact (by rw [u.regs])

def i205e4e : Site where
  pc := 0x205e4e
  step := fun s => s.go (if (!s.bit) then 0x205e61 else 0x205e50)
  guard := fun s _ => s.test = 4
  sound := by
    intro r k root P s o h map u g
    exact u.keep (cond8 o h 5 0x11 (!s.bit) (u.ne g) b205e4e (by decide))

def i205e50 : Site where
  pc := 0x205e50
  step := fun s => s.set 0x205e53 3 ((s.g 3) + 1)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x205e53
      (inc_r64_effect_step 0x205e50 0x48 0xc3 (by decide) (by decide) (by decide))
      (inc_r64_effect_exact 0x205e50 0x48 0xc3 (by decide) (by decide) (by decide))
      h.pc b205e50 rfl rfl
    have z : Changed r k root 0x205e53 3 ((reg (stage r k) 3) + 1) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 3,.flags,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i205e53 : Site where
  pc := 0x205e53
  step := fun s => (s.go 0x205e56).signal 4 (condHolds 4 (cmpSpec (s.g 14) (s.g 3)))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x205e56
      (cmp_r64_r64_effect_step 0x205e53 0x49 0xde (by decide) (by decide))
      (cmp_r64_r64_effect_exact 0x205e53 0x49 0xde (by decide) (by decide))
      h.pc b205e53 rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    refine signal (u.keep z) ?_
    rw [cc,(Fetched.result edge o).next o]
    have f : flags t = (cmpSpec (reg (stage r k) 14) (reg (stage r k) 3)) := exactFlags e.flags
    change condHolds 4 (flags t) = _
    rw [f]
    exact (by rw [u.regs,u.regs])

def i205e56 : Site where
  pc := 0x205e56
  step := fun s => s.go (if (!s.bit) then 0x205df0 else 0x205e58)
  guard := fun s _ => s.test = 4
  sound := by
    intro r k root P s o h map u g
    exact u.keep (cond8 o h 5 0x98 (!s.bit) (u.ne g) b205e56 (by decide))

def i205e58 : Site where
  pc := 0x205e58
  step := fun s => s.set 0x205e5f 0 ((0xffffffffffffffea#64))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x205e5f
      (mov_r64_imm32_effect_step 0x205e58 0x48 0xc0 (by decide) (by decide) (by decide) 0xffffffea)
      (mov_r64_imm32_effect_exact 0x205e58 0x48 0xc0 (by decide) (by decide) (by decide) 0xffffffea)
      h.pc b205e58 rfl rfl
    have z : Changed r k root 0x205e5f 0 ((0xffffffffffffffea#64)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl)
    exact u.change z rfl

def i205e5f : Site where
  pc := 0x205e5f
  step := fun s => s.go 0x205e64
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    exact u.keep (jump8 o h 0x3 b205e5f (by decide))

def i205e61 : Site where
  pc := 0x205e61
  step := fun s => s.set 0x205e64 0 ((s.g 12))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x205e64
      (mov_r64_r64_effect_step 0x205e61 0x4c 0xe0 (by decide) (by decide))
      (mov_r64_r64_effect_exact 0x205e61 0x4c 0xe0 (by decide) (by decide))
      h.pc b205e61 rfl rfl
    have z : Changed r k root 0x205e64 0 ((reg (stage r k) 12)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

end Code
end RamfsPath
end JobChannel.HTTPS.Agent.Low
