import Harness.Proofs.ElfStep
import X86Proofs.Instructions.Add.Generated.Imm32.Triple
import X86Proofs.Instructions.Add.Generated.Imm8.Triple
import X86Proofs.Instructions.Add.Generated.RM.Triple
import X86Proofs.Instructions.Add.Generated.RR.Triple
import X86Proofs.Instructions.And.Generated.Imm32.Triple
import X86Proofs.Instructions.Cmov.Generated.RR.Triple
import X86Proofs.Instructions.Cmp.Generated.MImm8.Triple
import X86Proofs.Instructions.Cmp.Generated.RR.Triple
import X86Proofs.Instructions.Imul.Generated.RRImm8.Triple
import X86Proofs.Instructions.Inc.Generated.R.Triple
import X86Proofs.Instructions.Lea.Triple
import X86Proofs.Instructions.Mov.Generated.R8Imm8.Triple
import X86Proofs.Instructions.Mov.Generated.RM.Triple
import X86Proofs.Instructions.Mov.Triple
import X86Proofs.Instructions.MovLoad.Triple
import X86Proofs.Instructions.MovStore.Triple
import X86Proofs.Instructions.NopMem.Triple
import X86Proofs.Instructions.Or.Generated.R8.Triple
import X86Proofs.Instructions.Setcc.Generated.R8.Triple
import X86Proofs.Instructions.Shr.Generated.R.Triple
import X86Proofs.Instructions.Sub.Generated.Imm8.Triple
import X86Proofs.Instructions.Sub.Generated.RR.Triple
import X86Proofs.Instructions.Test.Generated.AccImm8.Triple
import X86Proofs.Instructions.Test.Generated.R8.Triple
import X86Proofs.Instructions.Test.Generated.RR.Triple
import X86Proofs.Instructions.Xor.Generated.RR.Triple

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.Low.ElfExec
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Harness.Proofs.KernelSupport.Paging Harness.Proofs.KernelSupport.LifterPaging Harness.Proofs.KernelSupport.KernelRamModel
open scoped X86.Runtime.Syntax
open X86.Machine.Bindings.PhysicalAccess
open Harness.Spec.Runtime Kernel.Spec.PinnedKernel Kernel.Spec.Guarantees Kernel.Spec.World
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Execution
open Device X86Proofs.VM Loop
open _root_.JobChannel.HTTPS.Agent.Low.Direct (Flow StackPart Protected)
open _root_.JobChannel.HTTPS.Agent.Low.Sched (R D M field area Trail Slot)
open _root_.JobChannel.HTTPS.Agent.Low.Channel
open _root_.JobChannel.HTTPS.Agent.Pipes (small_add)

variable {root ret sp p q a x w : Word} {r : KernelRun} {k l u n : Nat} {s : Slot}

open _root_.JobChannel.HTTPS.Agent.Low.Direct (virtualAt stackBelow)
open Transfer (userByte homeOf userAt)
open Startup.Window (Span Present)
variable {m m' : Ram} {src dst buf hub off info : Word} {i j t depth : Nat}
variable {A B : Nat → Prop} {P : Word → Prop}

def op2062c1 : Op .load :=
  writing 0x2062c1 0x2062c5 (.base 5 (.d8 0xc8)) 8 frame (by
    intro c r k gd y hy
    exact frameRange gd 56 8 (by decide) (by decide) y (by
      change area (R r k 5 + (0xc8#8).signExtend 64) 8 y at hy
      rw [BitVec.sub_eq_add_neg]
      exact hy)) (by
    intro r k root o h wr hi
    obtain ⟨d,_,_,_,regs,f⟩ := Trap.store64Step o h 0x48 (by decide) (.base 5 (.d8 0xc8)) (by decide) rfl rfl 6 b2062c1 rfl wr hi
    exact ⟨d,f,regs⟩)

def op2062c5 : Op .load :=
  reading 0x2062c5 0x2062c9 (.base 2 (.d8 0x10)) 4 [] (by
    intro r k root o h rd
    have b := rd.busData
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x2062c9
      (cmp_m32_imm8_effect_step_data 0x2062c5 (.base 2 (.d8 0x10)) (by decide) rfl rfl 0x0)
      (cmp_m32_imm8_effect_exact_data 0x2062c5 (.base 2 (.d8 0x10)) (by decide) rfl rfl 0x0)
      ⟨h.pc,b.limit,b⟩ b2062c5 rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.flags,.rip] : List Component); simp) rfl))

def op2062c9 : Op .load :=
  ⟨0x2062c9,fun r k => if cc (stage r k) 4 then 0x206506 else 0x2062cf,fun _ _ _ => True,[],by
    intro c r k root o h _
    have v := cond32 o h 4 0x237 _ rfl b2062c9 (by decide)
    exact ⟨v.dest,trailStill v.still,fun j _ => v.regs j⟩⟩

def op2062cf : Op .load :=
  straight 0x2062cf 0x2062d2 [12] (by
    intro r k root o h
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x2062d2
      (mov_r64_r64_effect_step 0x2062cf 0x49 0xfc (by decide) rfl)
      (mov_r64_r64_effect_exact 0x2062cf 0x49 0xfc (by decide) rfl)
      h.pc b2062cf rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.reg 12,.rip] : List Component); simp; simpa using ne) rfl))

def op2062d2 : Op .load :=
  straight 0x2062d2 0x2062d4 [6] (by
    intro r k root o h
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x2062d4
      (xor_r32_r32_effect_step 0x2062d2 0xf6 rfl)
      (xor_r32_r32_effect_exact 0x2062d2 0xf6 rfl)
      h.pc b2062d2 rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.reg 6,.flags,.rip] : List Component); simp; simpa using ne) rfl))

def op2062d4 : Op .load :=
  writing 0x2062d4 0x2062d8 (.base 5 (.d8 0xb8)) 8 frame (by
    intro c r k gd y hy
    exact frameRange gd 72 8 (by decide) (by decide) y (by
      change area (R r k 5 + (0xb8#8).signExtend 64) 8 y at hy
      rw [BitVec.sub_eq_add_neg]
      exact hy)) (by
    intro r k root o h wr hi
    obtain ⟨d,_,_,_,regs,f⟩ := Trap.store64Step o h 0x48 (by decide) (.base 5 (.d8 0xb8)) (by decide) rfl rfl 2 b2062d4 rfl wr hi
    exact ⟨d,f,regs⟩)

def op2062d8 : Op .load :=
  straight 0x2062d8 0x2062e0 [] (by
    intro r k root o h
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x2062e0
      (nop_m_effect_step 0x2062d8 [] (by decide) (by decide) (.sib 0 (some 0) 0 (.d32 0x0)) (by decide) rfl rfl)
      (nop_m_effect_exact 0x2062d8 [] (by decide) (by decide) (.sib 0 (some 0) 0 (.d32 0x0)) (by decide) rfl rfl)
      h.pc b2062d8 rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.rip] : List Component); simp) rfl))

def op2062e0 : Op .load :=
  straight 0x2062e0 0x2062e3 [1] (by
    intro r k root o h
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x2062e3
      (imul_r32_r32_imm8_effect_step 0x2062e0 0xce rfl 0x38)
      (imul_r32_r32_imm8_effect_exact 0x2062e0 0xce rfl 0x38)
      h.pc b2062e0 rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.reg 1,.flags,.rip] : List Component); simp; simpa using ne) rfl))

def op2062e3 : Op .load :=
  straight 0x2062e3 0x2062e8 [0] (by
    intro r k root o h
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x2062e8
      (mov_r32_imm32_effect_step 0x2062e3 0xb8 (by unfold MovImmOpcode; decide) 0x4)
      (mov_r32_imm32_effect_exact 0x2062e3 0xb8 (by unfold MovImmOpcode; decide) 0x4)
      h.pc b2062e3 rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.reg 0,.rip] : List Component); simp; simpa using ne) rfl))

def op2062e8 : Op .load :=
  reading 0x2062e8 0x2062ef (.base 1 (.d32 0x6295c0)) 4 [] (by
    intro r k root o h rd
    have b := rd.busData
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x2062ef
      (cmp_m32_imm8_effect_step_data 0x2062e8 (.base 1 (.d32 0x6295c0)) (by decide) rfl rfl 0x1)
      (cmp_m32_imm8_effect_exact_data 0x2062e8 (.base 1 (.d32 0x6295c0)) (by decide) rfl rfl 0x1)
      ⟨h.pc,b.limit,b⟩ b2062e8 rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.flags,.rip] : List Component); simp) rfl))

def op2062ef : Op .load :=
  ⟨0x2062ef,fun r k => if cc (stage r k) 5 then 0x2064f3 else 0x2062f5,fun _ _ _ => True,[],by
    intro c r k root o h _
    have v := cond32 o h 5 0x1fe _ rfl b2062ef (by decide)
    exact ⟨v.dest,trailStill v.still,fun j _ => v.regs j⟩⟩

def op2062f5 : Op .load :=
  writing 0x2062f5 0x2062f9 (.base 5 (.d8 0xb0)) 8 frame (by
    intro c r k gd y hy
    exact frameRange gd 80 8 (by decide) (by decide) y (by
      change area (R r k 5 + (0xb0#8).signExtend 64) 8 y at hy
      rw [BitVec.sub_eq_add_neg]
      exact hy)) (by
    intro r k root o h wr hi
    obtain ⟨d,_,_,_,regs,f⟩ := Trap.store64Step o h 0x48 (by decide) (.base 5 (.d8 0xb0)) (by decide) rfl rfl 6 b2062f5 rfl wr hi
    exact ⟨d,f,regs⟩)

def op2062f9 : Op .load :=
  reading 0x2062f9 0x206300 (.base 1 (.d32 0x6295c8)) 8 [0] (by
    intro r k root o h rd
    have b := rd.busData
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x206300
      (mov_r64_m64_effect_step_data 0x2062f9 0x48 (by decide) 0 (.base 1 (.d32 0x6295c8)) (by decide) rfl rfl)
      (mov_r64_m64_effect_exact_data 0x2062f9 0x48 (by decide) 0 (.base 1 (.d32 0x6295c8)) (by decide) rfl rfl)
      ⟨h.pc,b.limit,b⟩ b2062f9 rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.reg 0,.rip] : List Component); simp; simpa using ne) rfl))

def op206300 : Op .load :=
  writing 0x206300 0x206304 (.base 5 (.d8 0xa8)) 8 frame (by
    intro c r k gd y hy
    exact frameRange gd 88 8 (by decide) (by decide) y (by
      change area (R r k 5 + (0xa8#8).signExtend 64) 8 y at hy
      rw [BitVec.sub_eq_add_neg]
      exact hy)) (by
    intro r k root o h wr hi
    obtain ⟨d,_,_,_,regs,f⟩ := Trap.store64Step o h 0x48 (by decide) (.base 5 (.d8 0xa8)) (by decide) rfl rfl 0 b206300 rfl wr hi
    exact ⟨d,f,regs⟩)

def op206304 : Op .load :=
  reading 0x206304 0x20630b (.base 1 (.d32 0x6295d0)) 8 [0] (by
    intro r k root o h rd
    have b := rd.busData
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x20630b
      (mov_r64_m64_effect_step_data 0x206304 0x48 (by decide) 0 (.base 1 (.d32 0x6295d0)) (by decide) rfl rfl)
      (mov_r64_m64_effect_exact_data 0x206304 0x48 (by decide) 0 (.base 1 (.d32 0x6295d0)) (by decide) rfl rfl)
      ⟨h.pc,b.limit,b⟩ b206304 rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.reg 0,.rip] : List Component); simp; simpa using ne) rfl))

def op20630b : Op .load :=
  reading 0x20630b 0x206312 (.base 1 (.d32 0x6295e0)) 8 [2] (by
    intro r k root o h rd
    have b := rd.busData
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x206312
      (mov_r64_m64_effect_step_data 0x20630b 0x48 (by decide) 2 (.base 1 (.d32 0x6295e0)) (by decide) rfl rfl)
      (mov_r64_m64_effect_exact_data 0x20630b 0x48 (by decide) 2 (.base 1 (.d32 0x6295e0)) (by decide) rfl rfl)
      ⟨h.pc,b.limit,b⟩ b20630b rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.reg 2,.rip] : List Component); simp; simpa using ne) rfl))

def op206312 : Op .load :=
  writing 0x206312 0x206316 (.base 5 (.d8 0xa0)) 8 frame (by
    intro c r k gd y hy
    exact frameRange gd 96 8 (by decide) (by decide) y (by
      change area (R r k 5 + (0xa0#8).signExtend 64) 8 y at hy
      rw [BitVec.sub_eq_add_neg]
      exact hy)) (by
    intro r k root o h wr hi
    obtain ⟨d,_,_,_,regs,f⟩ := Trap.store64Step o h 0x48 (by decide) (.base 5 (.d8 0xa0)) (by decide) rfl rfl 2 b206312 rfl wr hi
    exact ⟨d,f,regs⟩)

def op206316 : Op .load :=
  reading 0x206316 0x20631d (.base 1 (.d32 0x6295e8)) 8 [1] (by
    intro r k root o h rd
    have b := rd.busData
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x20631d
      (mov_r64_m64_effect_step_data 0x206316 0x48 (by decide) 1 (.base 1 (.d32 0x6295e8)) (by decide) rfl rfl)
      (mov_r64_m64_effect_exact_data 0x206316 0x48 (by decide) 1 (.base 1 (.d32 0x6295e8)) (by decide) rfl rfl)
      ⟨h.pc,b.limit,b⟩ b206316 rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.reg 1,.rip] : List Component); simp; simpa using ne) rfl))

def op20631d : Op .load :=
  straight 0x20631d 0x206320 [3] (by
    intro r k root o h
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x206320
      (mov_r64_r64_effect_step 0x20631d 0x48 0xc3 (by decide) rfl)
      (mov_r64_r64_effect_exact 0x20631d 0x48 0xc3 (by decide) rfl)
      h.pc b20631d rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.reg 3,.rip] : List Component); simp; simpa using ne) rfl))

def op206320 : Op .load :=
  straight 0x206320 0x206327 [3] (by
    intro r k root o h
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x206327
      (and_r64_imm32_effect_step 0x206320 0x48 0xe3 0xfffff000 (by decide) rfl rfl)
      (and_r64_imm32_effect_exact 0x206320 0x48 0xe3 0xfffff000 (by decide) rfl rfl)
      h.pc b206320 rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.reg 3,.flags,.rip] : List Component); simp; simpa using ne) rfl))

def op206327 : Op .load :=
  writing 0x206327 0x20632b (.base 5 (.d8 0x98)) 8 frame (by
    intro c r k gd y hy
    exact frameRange gd 104 8 (by decide) (by decide) y (by
      change area (R r k 5 + (0x98#8).signExtend 64) 8 y at hy
      rw [BitVec.sub_eq_add_neg]
      exact hy)) (by
    intro r k root o h wr hi
    obtain ⟨d,_,_,_,regs,f⟩ := Trap.store64Step o h 0x48 (by decide) (.base 5 (.d8 0x98)) (by decide) rfl rfl 0 b206327 rfl wr hi
    exact ⟨d,f,regs⟩)

def op20632b : Op .load :=
  writing 0x20632b 0x20632f (.base 5 (.d8 0x90)) 8 frame (by
    intro c r k gd y hy
    exact frameRange gd 112 8 (by decide) (by decide) y (by
      change area (R r k 5 + (0x90#8).signExtend 64) 8 y at hy
      rw [BitVec.sub_eq_add_neg]
      exact hy)) (by
    intro r k root o h wr hi
    obtain ⟨d,_,_,_,regs,f⟩ := Trap.store64Step o h 0x48 (by decide) (.base 5 (.d8 0x90)) (by decide) rfl rfl 1 b20632b rfl wr hi
    exact ⟨d,f,regs⟩)

def op20632f : Op .load :=
  straight 0x20632f 0x206333 [14] (by
    intro r k root o h
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x206333
      (lea_r64_effect_step 0x20632f 0x4c (by decide) 6 (.sib 1 (some 0) 0 .none) (by decide) rfl rfl)
      (lea_r64_effect_exact 0x20632f 0x4c (by decide) 6 (.sib 1 (some 0) 0 .none) (by decide) rfl rfl)
      h.pc b20632f rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.reg 14,.rip] : List Component); simp; simpa using ne) rfl))

def op206333 : Op .load :=
  straight 0x206333 0x206336 [] (by
    intro r k root o h
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x206336
      (cmp_r64_r64_effect_step 0x206333 0x4c 0xf3 (by decide) rfl)
      (cmp_r64_r64_effect_exact 0x206333 0x4c 0xf3 (by decide) rfl)
      h.pc b206333 rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.flags,.rip] : List Component); simp) rfl))

def op206336 : Op .load :=
  ⟨0x206336,fun r k => if cc (stage r k) 3 then 0x206360 else 0x206338,fun _ _ _ => True,[],by
    intro c r k root o h _
    have v := cond8 o h 3 0x28 _ rfl b206336 (by decide)
    exact ⟨v.dest,trailStill v.still,fun j _ => v.regs j⟩⟩

def op206338 : Op .load :=
  straight 0x206338 0x206340 [] (by
    intro r k root o h
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x206340
      (nop_m_effect_step 0x206338 [] (by decide) (by decide) (.sib 0 (some 0) 0 (.d32 0x0)) (by decide) rfl rfl)
      (nop_m_effect_exact 0x206338 [] (by decide) (by decide) (.sib 0 (some 0) 0 (.d32 0x0)) (by decide) rfl rfl)
      h.pc b206338 rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.rip] : List Component); simp) rfl))

def op206340 : Op .load :=
  straight 0x206340 0x206343 [7] (by
    intro r k root o h
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x206343
      (mov_r64_r64_effect_step 0x206340 0x4c 0xe7 (by decide) rfl)
      (mov_r64_r64_effect_exact 0x206340 0x4c 0xe7 (by decide) rfl)
      h.pc b206340 rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.reg 7,.rip] : List Component); simp; simpa using ne) rfl))

def op206343 : Op .load :=
  straight 0x206343 0x206346 [6] (by
    intro r k root o h
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x206346
      (mov_r64_r64_effect_step 0x206343 0x48 0xde (by decide) rfl)
      (mov_r64_r64_effect_exact 0x206343 0x48 0xde (by decide) rfl)
      h.pc b206343 rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.reg 6,.rip] : List Component); simp; simpa using ne) rfl))

def op206346 : Op .load :=
  pushing 0x206346 0x2053e0 (fun _ _ => 0x20634b) (fun o h v => call o h rfl v 0xfffff095 b206346 (by decide))

def op20634b : Op .load :=
  straight 0x20634b 0x20634e [] (by
    intro r k root o h
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x20634e
      (test_r64_r64_effect_step 0x20634b 0x48 0xc0 (by decide) rfl)
      (test_r64_r64_effect_exact 0x20634b 0x48 0xc0 (by decide) rfl)
      h.pc b20634b rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.flags,.rip] : List Component); simp) rfl))

def op20634e : Op .load :=
  ⟨0x20634e,fun r k => if cc (stage r k) 5 then 0x2064cb else 0x206354,fun _ _ _ => True,[],by
    intro c r k root o h _
    have v := cond32 o h 5 0x177 _ rfl b20634e (by decide)
    exact ⟨v.dest,trailStill v.still,fun j _ => v.regs j⟩⟩

def op206354 : Op .load :=
  straight 0x206354 0x20635b [3] (by
    intro r k root o h
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x20635b
      (add_r64_imm32_effect_step 0x206354 0x48 0xc3 0x1000 (by decide) rfl rfl)
      (add_r64_imm32_effect_exact 0x206354 0x48 0xc3 0x1000 (by decide) rfl rfl)
      h.pc b206354 rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.reg 3,.flags,.rip] : List Component); simp; simpa using ne) rfl))

def op20635b : Op .load :=
  straight 0x20635b 0x20635e [] (by
    intro r k root o h
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x20635e
      (cmp_r64_r64_effect_step 0x20635b 0x4c 0xf3 (by decide) rfl)
      (cmp_r64_r64_effect_exact 0x20635b 0x4c 0xf3 (by decide) rfl)
      h.pc b20635b rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.flags,.rip] : List Component); simp) rfl))

def op20635e : Op .load :=
  ⟨0x20635e,fun r k => if cc (stage r k) 2 then 0x206340 else 0x206360,fun _ _ _ => True,[],by
    intro c r k root o h _
    have v := cond8 o h 2 0xe0 _ rfl b20635e (by decide)
    exact ⟨v.dest,trailStill v.still,fun j _ => v.regs j⟩⟩

def op206360 : Op .load :=
  writing 0x206360 0x206368 (.base 5 (.d8 0xd0)) 8 frame (by
    intro c r k gd y hy
    exact frameRange gd 48 8 (by decide) (by decide) y (by
      change area (R r k 5 + (0xd0#8).signExtend 64) 8 y at hy
      rw [BitVec.sub_eq_add_neg]
      exact hy)) (by
    intro r k root o h wr hi
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    let addr := (show AddrMode from (.base 5 (.d8 0xd0))).addr (stage r k) 0x206368
    have w : Writable (stage r k).external.ram addr 8 := by rw [stage_ram]; exact wr
    obtain ⟨_,st⟩ := store h 0x206368 ((0xfffffff4#32).signExtend 64) w
      (mov_m64_imm32_effect_step_data 0x206360 0x48 (by decide) (.base 5 (.d8 0xd0)) (by decide) rfl rfl 0xfffffff4)
      (mov_m64_imm32_effect_exact_data 0x206360 0x48 (by decide) (.base 5 (.d8 0xd0)) (by decide) rfl rfl 0xfffffff4)
      ⟨h.pc,w.valid root⟩ b206360 (Lift.applyWrites_mem_external _ _ _) rfl
      (by intro j; change _ ∉ [Component.mem _ _,.rip]; simp)
    exact rangeStore o h.covered st hi)

def op206368 : Op .load :=
  straight 0x206368 0x20636b [15] (by
    intro r k root o h
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x20636b
      (xor_r32_r32_rex_effect_step 0x206368 0x45 0xff (by decide) rfl)
      (xor_r32_r32_rex_effect_exact 0x206368 0x45 0xff (by decide) rfl)
      h.pc b206368 rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.reg 15,.flags,.rip] : List Component); simp; simpa using ne) rfl))

def op20636b : Op .load :=
  straight 0x20636b 0x2063a6 [] (by
    intro r k root o h
    have v := jump8 o h 0x39 b20636b (by decide)
    exact ⟨v.toNext,fun j _ => v.regs j⟩)

def op206370 : Op .load :=
  straight 0x206370 0x206373 [1] (by
    intro r k root o h
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x206373
      (mov_r64_r64_effect_step 0x206370 0x48 0xc1 (by decide) rfl)
      (mov_r64_r64_effect_exact 0x206370 0x48 0xc1 (by decide) rfl)
      h.pc b206370 rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.reg 1,.rip] : List Component); simp; simpa using ne) rfl))

def op206373 : Op .load :=
  straight 0x206373 0x206377 [1] (by
    intro r k root o h
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x206377
      (shr_r64_imm8_effect_step 0x206373 0x48 0xe9 0x20 (by decide) rfl rfl)
      (shr_r64_imm8_effect_exact 0x206373 0x48 0xe9 0x20 (by decide) rfl rfl)
      h.pc b206373 rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.reg 1,.flags,.rip] : List Component); simp; simpa using ne) rfl))

def op206377 : Op .load :=
  straight 0x206377 0x206381 [2] (by
    intro r k root o h
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x206381
      (mov_r64_imm64_effect_step 0x206377 0x48 0xba (by decide) (by unfold MovImmOpcode; decide) 0xffff800000000000)
      (mov_r64_imm64_effect_exact 0x206377 0x48 0xba (by decide) (by unfold MovImmOpcode; decide) 0xffff800000000000)
      h.pc b206377 rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.reg 2,.rip] : List Component); simp; simpa using ne) rfl))

def op206381 : Op .load :=
  straight 0x206381 0x206385 [7] (by
    intro r k root o h
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x206385
      (lea_r64_effect_step 0x206381 0x48 (by decide) 7 (.sib 0 (some 2) 0 .none) (by decide) rfl rfl)
      (lea_r64_effect_exact 0x206381 0x48 (by decide) 7 (.sib 0 (some 2) 0 .none) (by decide) rfl rfl)
      h.pc b206381 rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.reg 7,.rip] : List Component); simp; simpa using ne) rfl))

def op206385 : Op .load :=
  straight 0x206385 0x206388 [] (by
    intro r k root o h
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x206388
      (test_r64_r64_effect_step 0x206385 0x48 0xc9 (by decide) rfl)
      (test_r64_r64_effect_exact 0x206385 0x48 0xc9 (by decide) rfl)
      h.pc b206385 rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.flags,.rip] : List Component); simp) rfl))

def op206388 : Op .load :=
  straight 0x206388 0x20638c [7] (by
    intro r k root o h
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x20638c
      (cmov_r64_r64_effect_step 0x206388 4 0x48 (by decide) 0xf8 rfl (cc (stage r k) 4))
      (cmov_r64_r64_effect_exact 0x206388 4 0x48 (by decide) 0xf8 rfl (cc (stage r k) 4))
      ⟨h.pc,rfl⟩ b206388 rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.reg 7,.rip] : List Component); simp; simpa using ne) rfl))

def op20638c : Op .load :=
  straight 0x20638c 0x20638e [6] (by
    intro r k root o h
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x20638e
      (xor_r32_r32_effect_step 0x20638c 0xf6 rfl)
      (xor_r32_r32_effect_exact 0x20638c 0xf6 rfl)
      h.pc b20638c rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.reg 6,.flags,.rip] : List Component); simp; simpa using ne) rfl))

def op20638e : Op .load :=
  straight 0x20638e 0x206391 [2] (by
    intro r k root o h
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x206391
      (mov_r64_r64_effect_step 0x20638e 0x4c 0xea (by decide) rfl)
      (mov_r64_r64_effect_exact 0x20638e 0x4c 0xea (by decide) rfl)
      h.pc b20638e rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.reg 2,.rip] : List Component); simp; simpa using ne) rfl))

def op206391 : Op .load :=
  pushing 0x206391 0x206ef0 (fun _ _ => 0x206396) (fun o h v => call o h rfl v 0xb5a b206391 (by decide))

def op206396 : Op .load :=
  straight 0x206396 0x206399 [3] (by
    intro r k root o h
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x206399
      (mov_r64_r64_effect_step 0x206396 0x4c 0xeb (by decide) rfl)
      (mov_r64_r64_effect_exact 0x206396 0x4c 0xeb (by decide) rfl)
      h.pc b206396 rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.reg 3,.rip] : List Component); simp; simpa using ne) rfl))

def op206399 : Op .load :=
  straight 0x206399 0x20639c [15] (by
    intro r k root o h
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x20639c
      (add_r64_r64_effect_step 0x206399 0x49 0xdf (by decide) rfl)
      (add_r64_r64_effect_exact 0x206399 0x49 0xdf (by decide) rfl)
      h.pc b206399 rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.reg 15,.flags,.rip] : List Component); simp; simpa using ne) rfl))

def op20639c : Op .load :=
  straight 0x20639c 0x20639e [0] (by
    intro r k root o h
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x20639e
      (mov_r8_imm8_effect_step 0x20639c 0xb0 (by decide) 0x1)
      (mov_r8_imm8_effect_exact 0x20639c 0xb0 (by decide) 0x1)
      h.pc b20639c rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.reg 0,.rip] : List Component); simp; simpa using ne) rfl))

def op20639e : Op .load :=
  straight 0x20639e 0x2063a0 [] (by
    intro r k root o h
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x2063a0
      (test_r8_r8_effect_step 0x20639e 0xc0 rfl (by decide) (by decide))
      (test_r8_r8_effect_exact 0x20639e 0xc0 rfl (by decide) (by decide))
      h.pc b20639e rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.flags,.rip] : List Component); simp) rfl))

def op2063a0 : Op .load :=
  ⟨0x2063a0,fun r k => if cc (stage r k) 4 then 0x2064d3 else 0x2063a6,fun _ _ _ => True,[],by
    intro c r k root o h _
    have v := cond32 o h 4 0x12d _ rfl b2063a0 (by decide)
    exact ⟨v.dest,trailStill v.still,fun j _ => v.regs j⟩⟩

def op2063a6 : Op .load :=
  reading 0x2063a6 0x2063aa (.base 5 (.d8 0x90)) 8 [14] (by
    intro r k root o h rd
    have b := rd.busData
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x2063aa
      (mov_r64_m64_effect_step_data 0x2063a6 0x4c (by decide) 6 (.base 5 (.d8 0x90)) (by decide) rfl rfl)
      (mov_r64_m64_effect_exact_data 0x2063a6 0x4c (by decide) 6 (.base 5 (.d8 0x90)) (by decide) rfl rfl)
      ⟨h.pc,b.limit,b⟩ b2063a6 rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.reg 14,.rip] : List Component); simp; simpa using ne) rfl))

def op2063aa : Op .load :=
  straight 0x2063aa 0x2063ad [14] (by
    intro r k root o h
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x2063ad
      (sub_r64_r64_effect_step 0x2063aa 0x4d 0xfe (by decide) rfl)
      (sub_r64_r64_effect_exact 0x2063aa 0x4d 0xfe (by decide) rfl)
      h.pc b2063aa rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.reg 14,.flags,.rip] : List Component); simp; simpa using ne) rfl))

def op2063ad : Op .load :=
  ⟨0x2063ad,fun r k => if cc (stage r k) 6 then 0x2064c3 else 0x2063b3,fun _ _ _ => True,[],by
    intro c r k root o h _
    have v := cond32 o h 6 0x110 _ rfl b2063ad (by decide)
    exact ⟨v.dest,trailStill v.still,fun j _ => v.regs j⟩⟩

def op2063b3 : Op .load :=
  reading 0x2063b3 0x2063b7 (.base 5 (.d8 0x98)) 8 [0] (by
    intro r k root o h rd
    have b := rd.busData
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x2063b7
      (mov_r64_m64_effect_step_data 0x2063b3 0x48 (by decide) 0 (.base 5 (.d8 0x98)) (by decide) rfl rfl)
      (mov_r64_m64_effect_exact_data 0x2063b3 0x48 (by decide) 0 (.base 5 (.d8 0x98)) (by decide) rfl rfl)
      ⟨h.pc,b.limit,b⟩ b2063b3 rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.reg 0,.rip] : List Component); simp; simpa using ne) rfl))

def op2063b7 : Op .load :=
  straight 0x2063b7 0x2063bb [3] (by
    intro r k root o h
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x2063bb
      (lea_r64_effect_step 0x2063b7 0x49 (by decide) 3 (.sib 15 (some 0) 0 .none) (by decide) rfl rfl)
      (lea_r64_effect_exact 0x2063b7 0x49 (by decide) 3 (.sib 15 (some 0) 0 .none) (by decide) rfl rfl)
      h.pc b2063b7 rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.reg 3,.rip] : List Component); simp; simpa using ne) rfl))

def op2063bb : Op .load :=
  straight 0x2063bb 0x2063be [7] (by
    intro r k root o h
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x2063be
      (mov_r64_r64_effect_step 0x2063bb 0x4c 0xe7 (by decide) rfl)
      (mov_r64_r64_effect_exact 0x2063bb 0x4c 0xe7 (by decide) rfl)
      h.pc b2063bb rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.reg 7,.rip] : List Component); simp; simpa using ne) rfl))

def op2063be : Op .load :=
  straight 0x2063be 0x2063c1 [6] (by
    intro r k root o h
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x2063c1
      (mov_r64_r64_effect_step 0x2063be 0x48 0xde (by decide) rfl)
      (mov_r64_r64_effect_exact 0x2063be 0x48 0xde (by decide) rfl)
      h.pc b2063be rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.reg 6,.rip] : List Component); simp; simpa using ne) rfl))

def op2063c1 : Op .load :=
  pushing 0x2063c1 0x2056b0 (fun _ _ => 0x2063c6) (fun o h v => call o h rfl v 0xfffff2ea b2063c1 (by decide))

def op2063c6 : Op .load :=
  straight 0x2063c6 0x2063c9 [] (by
    intro r k root o h
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x2063c9
      (test_r64_r64_effect_step 0x2063c6 0x48 0xc0 (by decide) rfl)
      (test_r64_r64_effect_exact 0x2063c6 0x48 0xc0 (by decide) rfl)
      h.pc b2063c6 rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.flags,.rip] : List Component); simp) rfl))

def op2063c9 : Op .load :=
  ⟨0x2063c9,fun r k => if cc (stage r k) 4 then 0x206470 else 0x2063cf,fun _ _ _ => True,[],by
    intro c r k root o h _
    have v := cond32 o h 4 0xa1 _ rfl b2063c9 (by decide)
    exact ⟨v.dest,trailStill v.still,fun j _ => v.regs j⟩⟩

def op2063cf : Op .load :=
  straight 0x2063cf 0x2063d5 [3] (by
    intro r k root o h
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x2063d5
      (and_r32_imm32_effect_step 0x2063cf 0xe3 0xfff rfl rfl)
      (and_r32_imm32_effect_exact 0x2063cf 0xe3 0xfff rfl rfl)
      h.pc b2063cf rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.reg 3,.flags,.rip] : List Component); simp; simpa using ne) rfl))

def op2063d5 : Op .load :=
  straight 0x2063d5 0x2063db [13] (by
    intro r k root o h
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x2063db
      (mov_r32_imm32_rex_effect_step 0x2063d5 0x41 0xbd (by decide) (by unfold MovImmOpcode; decide) 0x1000)
      (mov_r32_imm32_rex_effect_exact 0x2063d5 0x41 0xbd (by decide) (by unfold MovImmOpcode; decide) 0x1000)
      h.pc b2063d5 rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.reg 13,.rip] : List Component); simp; simpa using ne) rfl))

def op2063db : Op .load :=
  straight 0x2063db 0x2063de [13] (by
    intro r k root o h
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x2063de
      (sub_r64_r64_effect_step 0x2063db 0x49 0xdd (by decide) rfl)
      (sub_r64_r64_effect_exact 0x2063db 0x49 0xdd (by decide) rfl)
      h.pc b2063db rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.reg 13,.flags,.rip] : List Component); simp; simpa using ne) rfl))

def op2063de : Op .load :=
  straight 0x2063de 0x2063e1 [] (by
    intro r k root o h
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x2063e1
      (cmp_r64_r64_effect_step 0x2063de 0x4d 0xf5 (by decide) rfl)
      (cmp_r64_r64_effect_exact 0x2063de 0x4d 0xf5 (by decide) rfl)
      h.pc b2063de rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.flags,.rip] : List Component); simp) rfl))

def op2063e1 : Op .load :=
  straight 0x2063e1 0x2063e5 [13] (by
    intro r k root o h
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x2063e5
      (cmov_r64_r64_effect_step 0x2063e1 3 0x4d (by decide) 0xee rfl (cc (stage r k) 3))
      (cmov_r64_r64_effect_exact 0x2063e1 3 0x4d (by decide) 0xee rfl (cc (stage r k) 3))
      ⟨h.pc,rfl⟩ b2063e1 rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.reg 13,.rip] : List Component); simp; simpa using ne) rfl))

def op2063e5 : Op .load :=
  reading 0x2063e5 0x2063e9 (.base 5 (.d8 0xa0)) 8 [3] (by
    intro r k root o h rd
    have b := rd.busData
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x2063e9
      (mov_r64_m64_effect_step_data 0x2063e5 0x48 (by decide) 3 (.base 5 (.d8 0xa0)) (by decide) rfl rfl)
      (mov_r64_m64_effect_exact_data 0x2063e5 0x48 (by decide) 3 (.base 5 (.d8 0xa0)) (by decide) rfl rfl)
      ⟨h.pc,b.limit,b⟩ b2063e5 rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.reg 3,.rip] : List Component); simp; simpa using ne) rfl))

def op2063e9 : Op .load :=
  straight 0x2063e9 0x2063ec [3] (by
    intro r k root o h
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x2063ec
      (sub_r64_r64_effect_step 0x2063e9 0x4c 0xfb (by decide) rfl)
      (sub_r64_r64_effect_exact 0x2063e9 0x4c 0xfb (by decide) rfl)
      h.pc b2063e9 rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.reg 3,.flags,.rip] : List Component); simp; simpa using ne) rfl))

def op2063ec : Op .load :=
  ⟨0x2063ec,fun r k => if cc (stage r k) 6 then 0x206370 else 0x2063ee,fun _ _ _ => True,[],by
    intro c r k root o h _
    have v := cond8 o h 6 0x82 _ rfl b2063ec (by decide)
    exact ⟨v.dest,trailStill v.still,fun j _ => v.regs j⟩⟩

def op2063ee : Op .load :=
  straight 0x2063ee 0x2063f1 [] (by
    intro r k root o h
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x2063f1
      (cmp_r64_r64_effect_step 0x2063ee 0x49 0xdd (by decide) rfl)
      (cmp_r64_r64_effect_exact 0x2063ee 0x49 0xdd (by decide) rfl)
      h.pc b2063ee rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.flags,.rip] : List Component); simp) rfl))

def op2063f1 : Op .load :=
  straight 0x2063f1 0x2063f5 [3] (by
    intro r k root o h
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x2063f5
      (cmov_r64_r64_effect_step 0x2063f1 2 0x49 (by decide) 0xdd rfl (cc (stage r k) 2))
      (cmov_r64_r64_effect_exact 0x2063f1 2 0x49 (by decide) 0xdd rfl (cc (stage r k) 2))
      ⟨h.pc,rfl⟩ b2063f1 rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.reg 3,.rip] : List Component); simp; simpa using ne) rfl))

def op2063f5 : Op .load :=
  straight 0x2063f5 0x2063f8 [1] (by
    intro r k root o h
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x2063f8
      (mov_r64_r64_effect_step 0x2063f5 0x48 0xc1 (by decide) rfl)
      (mov_r64_r64_effect_exact 0x2063f5 0x48 0xc1 (by decide) rfl)
      h.pc b2063f5 rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.reg 1,.rip] : List Component); simp; simpa using ne) rfl))

def op2063f8 : Op .load :=
  straight 0x2063f8 0x2063fc [1] (by
    intro r k root o h
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x2063fc
      (shr_r64_imm8_effect_step 0x2063f8 0x48 0xe9 0x20 (by decide) rfl rfl)
      (shr_r64_imm8_effect_exact 0x2063f8 0x48 0xe9 0x20 (by decide) rfl rfl)
      h.pc b2063f8 rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.reg 1,.flags,.rip] : List Component); simp; simpa using ne) rfl))

def op2063fc : Op .load :=
  straight 0x2063fc 0x206406 [2] (by
    intro r k root o h
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x206406
      (mov_r64_imm64_effect_step 0x2063fc 0x48 0xba (by decide) (by unfold MovImmOpcode; decide) 0xffff800000000000)
      (mov_r64_imm64_effect_exact 0x2063fc 0x48 0xba (by decide) (by unfold MovImmOpcode; decide) 0xffff800000000000)
      h.pc b2063fc rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.reg 2,.rip] : List Component); simp; simpa using ne) rfl))

def op206406 : Op .load :=
  straight 0x206406 0x206409 [2] (by
    intro r k root o h
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x206409
      (add_r64_r64_effect_step 0x206406 0x48 0xc2 (by decide) rfl)
      (add_r64_r64_effect_exact 0x206406 0x48 0xc2 (by decide) rfl)
      h.pc b206406 rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.reg 2,.flags,.rip] : List Component); simp; simpa using ne) rfl))

def op206409 : Op .load :=
  straight 0x206409 0x20640c [] (by
    intro r k root o h
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x20640c
      (test_r64_r64_effect_step 0x206409 0x48 0xc9 (by decide) rfl)
      (test_r64_r64_effect_exact 0x206409 0x48 0xc9 (by decide) rfl)
      h.pc b206409 rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.flags,.rip] : List Component); simp) rfl))

def op20640c : Op .load :=
  straight 0x20640c 0x206410 [2] (by
    intro r k root o h
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x206410
      (cmov_r64_r64_effect_step 0x20640c 4 0x48 (by decide) 0xd0 rfl (cc (stage r k) 4))
      (cmov_r64_r64_effect_exact 0x20640c 4 0x48 (by decide) 0xd0 rfl (cc (stage r k) 4))
      ⟨h.pc,rfl⟩ b20640c rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.reg 2,.rip] : List Component); simp; simpa using ne) rfl))

def op206410 : Op .load :=
  straight 0x206410 0x206413 [] (by
    intro r k root o h
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x206413
      (test_r64_r64_effect_step 0x206410 0x48 0xdb (by decide) rfl)
      (test_r64_r64_effect_exact 0x206410 0x48 0xdb (by decide) rfl)
      h.pc b206410 rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.flags,.rip] : List Component); simp) rfl))

def op206413 : Op .load :=
  ⟨0x206413,fun r k => if cc (stage r k) 4 then 0x206399 else 0x206415,fun _ _ _ => True,[],by
    intro c r k root o h _
    have v := cond8 o h 4 0x84 _ rfl b206413 (by decide)
    exact ⟨v.dest,trailStill v.still,fun j _ => v.regs j⟩⟩

def op206415 : Op .load :=
  reading 0x206415 0x206419 (.base 5 (.d8 0xa8)) 8 [0] (by
    intro r k root o h rd
    have b := rd.busData
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x206419
      (mov_r64_m64_effect_step_data 0x206415 0x48 (by decide) 0 (.base 5 (.d8 0xa8)) (by decide) rfl rfl)
      (mov_r64_m64_effect_exact_data 0x206415 0x48 (by decide) 0 (.base 5 (.d8 0xa8)) (by decide) rfl rfl)
      ⟨h.pc,b.limit,b⟩ b206415 rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.reg 0,.rip] : List Component); simp; simpa using ne) rfl))

def op206419 : Op .load :=
  straight 0x206419 0x20641d [6] (by
    intro r k root o h
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x20641d
      (lea_r64_effect_step 0x206419 0x49 (by decide) 6 (.sib 15 (some 0) 0 .none) (by decide) rfl rfl)
      (lea_r64_effect_exact 0x206419 0x49 (by decide) 6 (.sib 15 (some 0) 0 .none) (by decide) rfl rfl)
      h.pc b206419 rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.reg 6,.rip] : List Component); simp; simpa using ne) rfl))

def op20641d : Op .load :=
  reading 0x20641d 0x206421 (.base 5 (.d8 0xc8)) 8 [7] (by
    intro r k root o h rd
    have b := rd.busData
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x206421
      (mov_r64_m64_effect_step_data 0x20641d 0x48 (by decide) 7 (.base 5 (.d8 0xc8)) (by decide) rfl rfl)
      (mov_r64_m64_effect_exact_data 0x20641d 0x48 (by decide) 7 (.base 5 (.d8 0xc8)) (by decide) rfl rfl)
      ⟨h.pc,b.limit,b⟩ b20641d rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.reg 7,.rip] : List Component); simp; simpa using ne) rfl))

def op206421 : Op .load :=
  reading 0x206421 0x206425 (.base 7 (.d8 0x10)) 8 [0] (by
    intro r k root o h rd
    have b := rd.busData
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x206425
      (mov_r64_m64_effect_step_data 0x206421 0x48 (by decide) 0 (.base 7 (.d8 0x10)) (by decide) rfl rfl)
      (mov_r64_m64_effect_exact_data 0x206421 0x48 (by decide) 0 (.base 7 (.d8 0x10)) (by decide) rfl rfl)
      ⟨h.pc,b.limit,b⟩ b206421 rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.reg 0,.rip] : List Component); simp; simpa using ne) rfl))

def op206425 : Op .load :=
  straight 0x206425 0x206428 [0] (by
    intro r k root o h
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x206428
      (sub_r64_r64_effect_step 0x206425 0x48 0xf0 (by decide) rfl)
      (sub_r64_r64_effect_exact 0x206425 0x48 0xf0 (by decide) rfl)
      h.pc b206425 rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.reg 0,.flags,.rip] : List Component); simp; simpa using ne) rfl))

def op206428 : Op .load :=
  straight 0x206428 0x20642b [1] (by
    intro r k root o h
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x20642b
      (setcc_r8_effect_step 0x206428 2 0xc1 rfl (by decide) (cc (stage r k) 2))
      (setcc_r8_effect_exact 0x206428 2 0xc1 rfl (by decide) (cc (stage r k) 2))
      ⟨h.pc,rfl⟩ b206428 rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.reg 1,.rip] : List Component); simp; simpa using ne) rfl))

def op20642b : Op .load :=
  straight 0x20642b 0x20642e [] (by
    intro r k root o h
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x20642e
      (cmp_r64_r64_effect_step 0x20642b 0x48 0xd8 (by decide) rfl)
      (cmp_r64_r64_effect_exact 0x20642b 0x48 0xd8 (by decide) rfl)
      h.pc b20642b rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.flags,.rip] : List Component); simp) rfl))

def op20642e : Op .load :=
  straight 0x20642e 0x206431 [0] (by
    intro r k root o h
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x206431
      (setcc_r8_effect_step 0x20642e 2 0xc0 rfl (by decide) (cc (stage r k) 2))
      (setcc_r8_effect_exact 0x20642e 2 0xc0 rfl (by decide) (cc (stage r k) 2))
      ⟨h.pc,rfl⟩ b20642e rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.reg 0,.rip] : List Component); simp; simpa using ne) rfl))

def op206431 : Op .load :=
  straight 0x206431 0x206433 [0] (by
    intro r k root o h
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x206433
      (or_r8_r8_effect_step 0x206431 0xc8 rfl (by decide) (by decide))
      (or_r8_r8_effect_exact 0x206431 0xc8 rfl (by decide) (by decide))
      h.pc b206431 rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.reg 0,.flags,.rip] : List Component); simp; simpa using ne) rfl))

def op206433 : Op .load :=
  reading 0x206433 0x206436 (.base 7 .none) 4 [] (by
    intro r k root o h rd
    have b := rd.busData
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x206436
      (cmp_m32_imm8_effect_step_data 0x206433 (.base 7 .none) (by decide) rfl rfl 0x0)
      (cmp_m32_imm8_effect_exact_data 0x206433 (.base 7 .none) (by decide) rfl rfl 0x0)
      ⟨h.pc,b.limit,b⟩ b206433 rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.flags,.rip] : List Component); simp) rfl))

def op206436 : Op .load :=
  ⟨0x206436,fun r k => if cc (stage r k) 4 then 0x20647f else 0x206438,fun _ _ _ => True,[],by
    intro c r k root o h _
    have v := cond8 o h 4 0x47 _ rfl b206436 (by decide)
    exact ⟨v.dest,trailStill v.still,fun j _ => v.regs j⟩⟩

def op206438 : Op .load :=
  straight 0x206438 0x20643a [] (by
    intro r k root o h
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x20643a
      (test_r8_r8_effect_step 0x206438 0xc0 rfl (by decide) (by decide))
      (test_r8_r8_effect_exact 0x206438 0xc0 rfl (by decide) (by decide))
      h.pc b206438 rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.flags,.rip] : List Component); simp) rfl))

def op20643a : Op .load :=
  ⟨0x20643a,fun r k => if cc (stage r k) 5 then 0x206454 else 0x20643c,fun _ _ _ => True,[],by
    intro c r k root o h _
    have v := cond8 o h 5 0x18 _ rfl b20643a (by decide)
    exact ⟨v.dest,trailStill v.still,fun j _ => v.regs j⟩⟩

def op20643c : Op .load :=
  reading 0x20643c 0x206440 (.base 5 (.d8 0xc8)) 8 [0] (by
    intro r k root o h rd
    have b := rd.busData
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x206440
      (mov_r64_m64_effect_step_data 0x20643c 0x48 (by decide) 0 (.base 5 (.d8 0xc8)) (by decide) rfl rfl)
      (mov_r64_m64_effect_exact_data 0x20643c 0x48 (by decide) 0 (.base 5 (.d8 0xc8)) (by decide) rfl rfl)
      ⟨h.pc,b.limit,b⟩ b20643c rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.reg 0,.rip] : List Component); simp; simpa using ne) rfl))

def op206440 : Op .load :=
  reading 0x206440 0x206443 (.base 0 (.d8 0x4)) 4 [7] (by
    intro r k root o h rd
    have b := rd.busData
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x206443
      (mov_r32_m32_low_effect_step_data 0x206440 7 (.base 0 (.d8 0x4)) (by decide) rfl rfl)
      (mov_r32_m32_low_effect_exact_data 0x206440 7 (.base 0 (.d8 0x4)) (by decide) rfl rfl)
      ⟨h.pc,b.limit,b⟩ b206440 rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.reg 7,.rip] : List Component); simp; simpa using ne) rfl))

def op206443 : Op .load :=
  straight 0x206443 0x206446 [1] (by
    intro r k root o h
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x206446
      (mov_r64_r64_effect_step 0x206443 0x48 0xd9 (by decide) rfl)
      (mov_r64_r64_effect_exact 0x206443 0x48 0xd9 (by decide) rfl)
      h.pc b206443 rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.reg 1,.rip] : List Component); simp; simpa using ne) rfl))

def op206446 : Op .load :=
  pushing 0x206446 0x203380 (fun _ _ => 0x20644b) (fun o h v => call o h rfl v 0xffffcf35 b206446 (by decide))

def op20644b : Op .load :=
  straight 0x20644b 0x20644e [] (by
    intro r k root o h
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x20644e
      (cmp_r64_r64_effect_step 0x20644b 0x48 0xd8 (by decide) rfl)
      (cmp_r64_r64_effect_exact 0x20644b 0x48 0xd8 (by decide) rfl)
      h.pc b20644b rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.flags,.rip] : List Component); simp) rfl))

def op20644e : Op .load :=
  ⟨0x20644e,fun r k => if cc (stage r k) 4 then 0x206399 else 0x206454,fun _ _ _ => True,[],by
    intro c r k root o h _
    have v := cond32 o h 4 0xffffff45 _ rfl b20644e (by decide)
    exact ⟨v.dest,trailStill v.still,fun j _ => v.regs j⟩⟩

def op206454 : Op .load :=
  straight 0x206454 0x206456 [0] (by
    intro r k root o h
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x206456
      (xor_r32_r32_effect_step 0x206454 0xc0 rfl)
      (xor_r32_r32_effect_exact 0x206454 0xc0 rfl)
      h.pc b206454 rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.reg 0,.flags,.rip] : List Component); simp; simpa using ne) rfl))

def op206456 : Op .load :=
  writing 0x206456 0x20645e (.base 5 (.d8 0xd0)) 8 frame (by
    intro c r k gd y hy
    exact frameRange gd 48 8 (by decide) (by decide) y (by
      change area (R r k 5 + (0xd0#8).signExtend 64) 8 y at hy
      rw [BitVec.sub_eq_add_neg]
      exact hy)) (by
    intro r k root o h wr hi
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    let addr := (show AddrMode from (.base 5 (.d8 0xd0))).addr (stage r k) 0x20645e
    have w : Writable (stage r k).external.ram addr 8 := by rw [stage_ram]; exact wr
    obtain ⟨_,st⟩ := store h 0x20645e ((0xfffffff8#32).signExtend 64) w
      (mov_m64_imm32_effect_step_data 0x206456 0x48 (by decide) (.base 5 (.d8 0xd0)) (by decide) rfl rfl 0xfffffff8)
      (mov_m64_imm32_effect_exact_data 0x206456 0x48 (by decide) (.base 5 (.d8 0xd0)) (by decide) rfl rfl 0xfffffff8)
      ⟨h.pc,w.valid root⟩ b206456 (Lift.applyWrites_mem_external _ _ _) rfl
      (by intro j; change _ ∉ [Component.mem _ _,.rip]; simp)
    exact rangeStore o h.covered st hi)

def op20645e : Op .load :=
  straight 0x20645e 0x20639e [] (by
    intro r k root o h
    have v := jump32 o h 0xffffff3b b20645e (by decide)
    exact ⟨v.toNext,fun j _ => v.regs j⟩)

def op206470 : Op .load :=
  writing 0x206470 0x206478 (.base 5 (.d8 0xd0)) 8 frame (by
    intro c r k gd y hy
    exact frameRange gd 48 8 (by decide) (by decide) y (by
      change area (R r k 5 + (0xd0#8).signExtend 64) 8 y at hy
      rw [BitVec.sub_eq_add_neg]
      exact hy)) (by
    intro r k root o h wr hi
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    let addr := (show AddrMode from (.base 5 (.d8 0xd0))).addr (stage r k) 0x206478
    have w : Writable (stage r k).external.ram addr 8 := by rw [stage_ram]; exact wr
    obtain ⟨_,st⟩ := store h 0x206478 ((0xfffffff2#32).signExtend 64) w
      (mov_m64_imm32_effect_step_data 0x206470 0x48 (by decide) (.base 5 (.d8 0xd0)) (by decide) rfl rfl 0xfffffff2)
      (mov_m64_imm32_effect_exact_data 0x206470 0x48 (by decide) (.base 5 (.d8 0xd0)) (by decide) rfl rfl 0xfffffff2)
      ⟨h.pc,w.valid root⟩ b206470 (Lift.applyWrites_mem_external _ _ _) rfl
      (by intro j; change _ ∉ [Component.mem _ _,.rip]; simp)
    exact rangeStore o h.covered st hi)

def op206478 : Op .load :=
  straight 0x206478 0x20647a [0] (by
    intro r k root o h
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x20647a
      (xor_r32_r32_effect_step 0x206478 0xc0 rfl)
      (xor_r32_r32_effect_exact 0x206478 0xc0 rfl)
      h.pc b206478 rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.reg 0,.flags,.rip] : List Component); simp; simpa using ne) rfl))

def op20647a : Op .load :=
  straight 0x20647a 0x20639e [] (by
    intro r k root o h
    have v := jump32 o h 0xffffff1f b20647a (by decide)
    exact ⟨v.toNext,fun j _ => v.regs j⟩)

def op20647f : Op .load :=
  straight 0x20647f 0x206481 [] (by
    intro r k root o h
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x206481
      (test_r8_r8_effect_step 0x20647f 0xc0 rfl (by decide) (by decide))
      (test_r8_r8_effect_exact 0x20647f 0xc0 rfl (by decide) (by decide))
      h.pc b20647f rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.flags,.rip] : List Component); simp) rfl))

def op206481 : Op .load :=
  ⟨0x206481,fun r k => if cc (stage r k) 4 then 0x20648d else 0x206483,fun _ _ _ => True,[],by
    intro c r k root o h _
    have v := cond8 o h 4 0xa _ rfl b206481 (by decide)
    exact ⟨v.dest,trailStill v.still,fun j _ => v.regs j⟩⟩

def op206483 : Op .load :=
  writing 0x206483 0x20648b (.base 5 (.d8 0xd0)) 8 frame (by
    intro c r k gd y hy
    exact frameRange gd 48 8 (by decide) (by decide) y (by
      change area (R r k 5 + (0xd0#8).signExtend 64) 8 y at hy
      rw [BitVec.sub_eq_add_neg]
      exact hy)) (by
    intro r k root o h wr hi
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    let addr := (show AddrMode from (.base 5 (.d8 0xd0))).addr (stage r k) 0x20648b
    have w : Writable (stage r k).external.ram addr 8 := by rw [stage_ram]; exact wr
    obtain ⟨_,st⟩ := store h 0x20648b ((0xfffffff8#32).signExtend 64) w
      (mov_m64_imm32_effect_step_data 0x206483 0x48 (by decide) (.base 5 (.d8 0xd0)) (by decide) rfl rfl 0xfffffff8)
      (mov_m64_imm32_effect_exact_data 0x206483 0x48 (by decide) (.base 5 (.d8 0xd0)) (by decide) rfl rfl 0xfffffff8)
      ⟨h.pc,w.valid root⟩ b206483 (Lift.applyWrites_mem_external _ _ _) rfl
      (by intro j; change _ ∉ [Component.mem _ _,.rip]; simp)
    exact rangeStore o h.covered st hi)

def op20648b : Op .load :=
  straight 0x20648b 0x206478 [] (by
    intro r k root o h
    have v := jump8 o h 0xeb b20648b (by decide)
    exact ⟨v.toNext,fun j _ => v.regs j⟩)

def op20648d : Op .load :=
  reading 0x20648d 0x206491 (.base 5 (.d8 0xc8)) 8 [0] (by
    intro r k root o h rd
    have b := rd.busData
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x206491
      (mov_r64_m64_effect_step_data 0x20648d 0x48 (by decide) 0 (.base 5 (.d8 0xc8)) (by decide) rfl rfl)
      (mov_r64_m64_effect_exact_data 0x20648d 0x48 (by decide) 0 (.base 5 (.d8 0xc8)) (by decide) rfl rfl)
      ⟨h.pc,b.limit,b⟩ b20648d rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.reg 0,.rip] : List Component); simp; simpa using ne) rfl))

def op206491 : Op .load :=
  reading 0x206491 0x206495 (.base 0 (.d8 0x8)) 8 [6] (by
    intro r k root o h rd
    have b := rd.busData
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x206495
      (add_r64_m64_effect_step_data 0x206491 0x48 (by decide) 6 (.base 0 (.d8 0x8)) (by decide) rfl rfl)
      (add_r64_m64_effect_exact_data 0x206491 0x48 (by decide) 6 (.base 0 (.d8 0x8)) (by decide) rfl rfl)
      ⟨h.pc,b.limit,b⟩ b206491 rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.reg 6,.flags,.rip] : List Component); simp; simpa using ne) rfl))

def op206495 : Op .load :=
  straight 0x206495 0x206498 [1] (by
    intro r k root o h
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x206498
      (mov_r64_r64_effect_step 0x206495 0x48 0xf1 (by decide) rfl)
      (mov_r64_r64_effect_exact 0x206495 0x48 0xf1 (by decide) rfl)
      h.pc b206495 rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.reg 1,.rip] : List Component); simp; simpa using ne) rfl))

def op206498 : Op .load :=
  straight 0x206498 0x20649c [1] (by
    intro r k root o h
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x20649c
      (shr_r64_imm8_effect_step 0x206498 0x48 0xe9 0x20 (by decide) rfl rfl)
      (shr_r64_imm8_effect_exact 0x206498 0x48 0xe9 0x20 (by decide) rfl rfl)
      h.pc b206498 rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.reg 1,.flags,.rip] : List Component); simp; simpa using ne) rfl))

def op20649c : Op .load :=
  straight 0x20649c 0x2064a6 [0] (by
    intro r k root o h
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x2064a6
      (mov_r64_imm64_effect_step 0x20649c 0x48 0xb8 (by decide) (by unfold MovImmOpcode; decide) 0xffff800000000000)
      (mov_r64_imm64_effect_exact 0x20649c 0x48 0xb8 (by decide) (by unfold MovImmOpcode; decide) 0xffff800000000000)
      h.pc b20649c rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.reg 0,.rip] : List Component); simp; simpa using ne) rfl))

def op2064a6 : Op .load :=
  straight 0x2064a6 0x2064a9 [0] (by
    intro r k root o h
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x2064a9
      (add_r64_r64_effect_step 0x2064a6 0x48 0xf0 (by decide) rfl)
      (add_r64_r64_effect_exact 0x2064a6 0x48 0xf0 (by decide) rfl)
      h.pc b2064a6 rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.reg 0,.flags,.rip] : List Component); simp; simpa using ne) rfl))

def op2064a9 : Op .load :=
  straight 0x2064a9 0x2064ac [] (by
    intro r k root o h
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x2064ac
      (test_r64_r64_effect_step 0x2064a9 0x48 0xc9 (by decide) rfl)
      (test_r64_r64_effect_exact 0x2064a9 0x48 0xc9 (by decide) rfl)
      h.pc b2064a9 rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.flags,.rip] : List Component); simp) rfl))

def op2064ac : Op .load :=
  straight 0x2064ac 0x2064b0 [0] (by
    intro r k root o h
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x2064b0
      (cmov_r64_r64_effect_step 0x2064ac 4 0x48 (by decide) 0xc6 rfl (cc (stage r k) 4))
      (cmov_r64_r64_effect_exact 0x2064ac 4 0x48 (by decide) 0xc6 rfl (cc (stage r k) 4))
      ⟨h.pc,rfl⟩ b2064ac rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.reg 0,.rip] : List Component); simp; simpa using ne) rfl))

def op2064b0 : Op .load :=
  straight 0x2064b0 0x2064b3 [7] (by
    intro r k root o h
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x2064b3
      (mov_r64_r64_effect_step 0x2064b0 0x48 0xd7 (by decide) rfl)
      (mov_r64_r64_effect_exact 0x2064b0 0x48 0xd7 (by decide) rfl)
      h.pc b2064b0 rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.reg 7,.rip] : List Component); simp; simpa using ne) rfl))

def op2064b3 : Op .load :=
  straight 0x2064b3 0x2064b6 [6] (by
    intro r k root o h
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x2064b6
      (mov_r64_r64_effect_step 0x2064b3 0x48 0xc6 (by decide) rfl)
      (mov_r64_r64_effect_exact 0x2064b3 0x48 0xc6 (by decide) rfl)
      h.pc b2064b3 rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.reg 6,.rip] : List Component); simp; simpa using ne) rfl))

def op2064b6 : Op .load :=
  straight 0x2064b6 0x2064b9 [2] (by
    intro r k root o h
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x2064b9
      (mov_r64_r64_effect_step 0x2064b6 0x48 0xda (by decide) rfl)
      (mov_r64_r64_effect_exact 0x2064b6 0x48 0xda (by decide) rfl)
      h.pc b2064b6 rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.reg 2,.rip] : List Component); simp; simpa using ne) rfl))

def op2064b9 : Op .load :=
  pushing 0x2064b9 0x206e60 (fun _ _ => 0x2064be) (fun o h v => call o h rfl v 0x9a2 b2064b9 (by decide))

def op2064be : Op .load :=
  straight 0x2064be 0x206399 [] (by
    intro r k root o h
    have v := jump32 o h 0xfffffed6 b2064be (by decide)
    exact ⟨v.toNext,fun j _ => v.regs j⟩)

def op2064c3 : Op .load :=
  straight 0x2064c3 0x2064c5 [0] (by
    intro r k root o h
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x2064c5
      (xor_r32_r32_effect_step 0x2064c3 0xc0 rfl)
      (xor_r32_r32_effect_exact 0x2064c3 0xc0 rfl)
      h.pc b2064c3 rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.reg 0,.flags,.rip] : List Component); simp; simpa using ne) rfl))

def op2064c5 : Op .load :=
  writing 0x2064c5 0x2064c9 (.base 5 (.d8 0xd0)) 8 frame (by
    intro c r k gd y hy
    exact frameRange gd 48 8 (by decide) (by decide) y (by
      change area (R r k 5 + (0xd0#8).signExtend 64) 8 y at hy
      rw [BitVec.sub_eq_add_neg]
      exact hy)) (by
    intro r k root o h wr hi
    obtain ⟨d,_,_,_,regs,f⟩ := Trap.store64Step o h 0x48 (by decide) (.base 5 (.d8 0xd0)) (by decide) rfl rfl 0 b2064c5 rfl wr hi
    exact ⟨d,f,regs⟩)

def op2064c9 : Op .load :=
  straight 0x2064c9 0x2064d3 [] (by
    intro r k root o h
    have v := jump8 o h 0x8 b2064c9 (by decide)
    exact ⟨v.toNext,fun j _ => v.regs j⟩)

def op2064cb : Op .load :=
  writing 0x2064cb 0x2064d3 (.base 5 (.d8 0xd0)) 8 frame (by
    intro c r k gd y hy
    exact frameRange gd 48 8 (by decide) (by decide) y (by
      change area (R r k 5 + (0xd0#8).signExtend 64) 8 y at hy
      rw [BitVec.sub_eq_add_neg]
      exact hy)) (by
    intro r k root o h wr hi
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    let addr := (show AddrMode from (.base 5 (.d8 0xd0))).addr (stage r k) 0x2064d3
    have w : Writable (stage r k).external.ram addr 8 := by rw [stage_ram]; exact wr
    obtain ⟨_,st⟩ := store h 0x2064d3 ((0xfffffff4#32).signExtend 64) w
      (mov_m64_imm32_effect_step_data 0x2064cb 0x48 (by decide) (.base 5 (.d8 0xd0)) (by decide) rfl rfl 0xfffffff4)
      (mov_m64_imm32_effect_exact_data 0x2064cb 0x48 (by decide) (.base 5 (.d8 0xd0)) (by decide) rfl rfl 0xfffffff4)
      ⟨h.pc,w.valid root⟩ b2064cb (Lift.applyWrites_mem_external _ _ _) rfl
      (by intro j; change _ ∉ [Component.mem _ _,.rip]; simp)
    exact rangeStore o h.covered st hi)

def op2064d3 : Op .load :=
  straight 0x2064d3 0x2064d5 [0] (by
    intro r k root o h
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x2064d5
      (xor_r32_r32_effect_step 0x2064d3 0xc0 rfl)
      (xor_r32_r32_effect_exact 0x2064d3 0xc0 rfl)
      h.pc b2064d3 rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.reg 0,.flags,.rip] : List Component); simp; simpa using ne) rfl))

def op2064d5 : Op .load :=
  reading 0x2064d5 0x2064d9 (.base 5 (.d8 0xd0)) 8 [2] (by
    intro r k root o h rd
    have b := rd.busData
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x2064d9
      (mov_r64_m64_effect_step_data 0x2064d5 0x48 (by decide) 2 (.base 5 (.d8 0xd0)) (by decide) rfl rfl)
      (mov_r64_m64_effect_exact_data 0x2064d5 0x48 (by decide) 2 (.base 5 (.d8 0xd0)) (by decide) rfl rfl)
      ⟨h.pc,b.limit,b⟩ b2064d5 rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.reg 2,.rip] : List Component); simp; simpa using ne) rfl))

def op2064d9 : Op .load :=
  straight 0x2064d9 0x2064dc [] (by
    intro r k root o h
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x2064dc
      (test_r64_r64_effect_step 0x2064d9 0x48 0xd2 (by decide) rfl)
      (test_r64_r64_effect_exact 0x2064d9 0x48 0xd2 (by decide) rfl)
      h.pc b2064d9 rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.flags,.rip] : List Component); simp) rfl))

def op2064dc : Op .load :=
  straight 0x2064dc 0x2064df [0] (by
    intro r k root o h
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x2064df
      (setcc_r8_effect_step 0x2064dc 5 0xc0 rfl (by decide) (cc (stage r k) 5))
      (setcc_r8_effect_exact 0x2064dc 5 0xc0 rfl (by decide) (cc (stage r k) 5))
      ⟨h.pc,rfl⟩ b2064dc rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.reg 0,.rip] : List Component); simp; simpa using ne) rfl))

def op2064df : Op .load :=
  reading 0x2064df 0x2064e3 (.base 5 (.d8 0xc0)) 8 [1] (by
    intro r k root o h rd
    have b := rd.busData
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x2064e3
      (mov_r64_m64_effect_step_data 0x2064df 0x48 (by decide) 1 (.base 5 (.d8 0xc0)) (by decide) rfl rfl)
      (mov_r64_m64_effect_exact_data 0x2064df 0x48 (by decide) 1 (.base 5 (.d8 0xc0)) (by decide) rfl rfl)
      ⟨h.pc,b.limit,b⟩ b2064df rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.reg 1,.rip] : List Component); simp; simpa using ne) rfl))

def op2064e3 : Op .load :=
  straight 0x2064e3 0x2064e7 [1] (by
    intro r k root o h
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x2064e7
      (cmov_r64_r64_effect_step 0x2064e3 5 0x48 (by decide) 0xca rfl (cc (stage r k) 5))
      (cmov_r64_r64_effect_exact 0x2064e3 5 0x48 (by decide) 0xca rfl (cc (stage r k) 5))
      ⟨h.pc,rfl⟩ b2064e3 rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.reg 1,.rip] : List Component); simp; simpa using ne) rfl))

def op2064e7 : Op .load :=
  writing 0x2064e7 0x2064eb (.base 5 (.d8 0xc0)) 8 frame (by
    intro c r k gd y hy
    exact frameRange gd 64 8 (by decide) (by decide) y (by
      change area (R r k 5 + (0xc0#8).signExtend 64) 8 y at hy
      rw [BitVec.sub_eq_add_neg]
      exact hy)) (by
    intro r k root o h wr hi
    obtain ⟨d,_,_,_,regs,f⟩ := Trap.store64Step o h 0x48 (by decide) (.base 5 (.d8 0xc0)) (by decide) rfl rfl 1 b2064e7 rfl wr hi
    exact ⟨d,f,regs⟩)

def op2064eb : Op .load :=
  reading 0x2064eb 0x2064ef (.base 5 (.d8 0xb8)) 8 [2] (by
    intro r k root o h rd
    have b := rd.busData
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x2064ef
      (mov_r64_m64_effect_step_data 0x2064eb 0x48 (by decide) 2 (.base 5 (.d8 0xb8)) (by decide) rfl rfl)
      (mov_r64_m64_effect_exact_data 0x2064eb 0x48 (by decide) 2 (.base 5 (.d8 0xb8)) (by decide) rfl rfl)
      ⟨h.pc,b.limit,b⟩ b2064eb rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.reg 2,.rip] : List Component); simp; simpa using ne) rfl))

def op2064ef : Op .load :=
  reading 0x2064ef 0x2064f3 (.base 5 (.d8 0xb0)) 8 [6] (by
    intro r k root o h rd
    have b := rd.busData
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x2064f3
      (mov_r64_m64_effect_step_data 0x2064ef 0x48 (by decide) 6 (.base 5 (.d8 0xb0)) (by decide) rfl rfl)
      (mov_r64_m64_effect_exact_data 0x2064ef 0x48 (by decide) 6 (.base 5 (.d8 0xb0)) (by decide) rfl rfl)
      ⟨h.pc,b.limit,b⟩ b2064ef rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.reg 6,.rip] : List Component); simp; simpa using ne) rfl))

def op2064f3 : Op .load :=
  straight 0x2064f3 0x2064f5 [] (by
    intro r k root o h
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x2064f5
      (test_al_imm8_effect_step 0x2064f3 0x3)
      (test_al_imm8_effect_exact 0x2064f3 0x3)
      h.pc b2064f3 rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.flags,.rip] : List Component); simp) rfl))

def op2064f5 : Op .load :=
  ⟨0x2064f5,fun r k => if cc (stage r k) 5 then 0x20650a else 0x2064f7,fun _ _ _ => True,[],by
    intro c r k root o h _
    have v := cond8 o h 5 0x13 _ rfl b2064f5 (by decide)
    exact ⟨v.dest,trailStill v.still,fun j _ => v.regs j⟩⟩

def op2064f7 : Op .load :=
  straight 0x2064f7 0x2064fa [6] (by
    intro r k root o h
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x2064fa
      (inc_r64_effect_step 0x2064f7 0x48 0xc6 (by decide) rfl rfl)
      (inc_r64_effect_exact 0x2064f7 0x48 0xc6 (by decide) rfl rfl)
      h.pc b2064f7 rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.reg 6,.flags,.rip] : List Component); simp; simpa using ne) rfl))

def op2064fa : Op .load :=
  reading 0x2064fa 0x2064fd (.base 2 (.d8 0x10)) 4 [0] (by
    intro r k root o h rd
    have b := rd.busData
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x2064fd
      (mov_r32_m32_low_effect_step_data 0x2064fa 0 (.base 2 (.d8 0x10)) (by decide) rfl rfl)
      (mov_r32_m32_low_effect_exact_data 0x2064fa 0 (.base 2 (.d8 0x10)) (by decide) rfl rfl)
      ⟨h.pc,b.limit,b⟩ b2064fa rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.reg 0,.rip] : List Component); simp; simpa using ne) rfl))

def op2064fd : Op .load :=
  straight 0x2064fd 0x206500 [] (by
    intro r k root o h
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x206500
      (cmp_r64_r64_effect_step 0x2064fd 0x48 0xc6 (by decide) rfl)
      (cmp_r64_r64_effect_exact 0x2064fd 0x48 0xc6 (by decide) rfl)
      h.pc b2064fd rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.flags,.rip] : List Component); simp) rfl))

def op206500 : Op .load :=
  ⟨0x206500,fun r k => if cc (stage r k) 2 then 0x2062e0 else 0x206506,fun _ _ _ => True,[],by
    intro c r k root o h _
    have v := cond32 o h 2 0xfffffdda _ rfl b206500 (by decide)
    exact ⟨v.dest,trailStill v.still,fun j _ => v.regs j⟩⟩

def op206506 : Op .load :=
  straight 0x206506 0x206508 [0] (by
    intro r k root o h
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x206508
      (xor_r32_r32_effect_step 0x206506 0xc0 rfl)
      (xor_r32_r32_effect_exact 0x206506 0xc0 rfl)
      h.pc b206506 rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.reg 0,.flags,.rip] : List Component); simp; simpa using ne) rfl))

def op206508 : Op .load :=
  straight 0x206508 0x20650e [] (by
    intro r k root o h
    have v := jump8 o h 0x4 b206508 (by decide)
    exact ⟨v.toNext,fun j _ => v.regs j⟩)

def op20650a : Op .load :=
  reading 0x20650a 0x20650e (.base 5 (.d8 0xc0)) 8 [0] (by
    intro r k root o h rd
    have b := rd.busData
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x20650e
      (mov_r64_m64_effect_step_data 0x20650a 0x48 (by decide) 0 (.base 5 (.d8 0xc0)) (by decide) rfl rfl)
      (mov_r64_m64_effect_exact_data 0x20650a 0x48 (by decide) 0 (.base 5 (.d8 0xc0)) (by decide) rfl rfl)
      ⟨h.pc,b.limit,b⟩ b20650a rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.reg 0,.rip] : List Component); simp; simpa using ne) rfl))

end JobChannel.HTTPS.Agent.Low.ElfExec
