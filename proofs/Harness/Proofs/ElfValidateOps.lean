import Harness.Proofs.ElfStep
import X86Proofs.Instructions.Add.Generated.Imm32.Triple
import X86Proofs.Instructions.Add.Generated.Imm8.Triple
import X86Proofs.Instructions.Add.Generated.RR.Triple
import X86Proofs.Instructions.And.Generated.Imm32.Triple
import X86Proofs.Instructions.And.Generated.Imm8.Triple
import X86Proofs.Instructions.Cmov.Generated.RR.Triple
import X86Proofs.Instructions.Cmp.Generated.Imm32.Triple
import X86Proofs.Instructions.Cmp.Generated.Imm8.Triple
import X86Proofs.Instructions.Cmp.Generated.M8Imm8.Triple
import X86Proofs.Instructions.Cmp.Generated.MImm8.Triple
import X86Proofs.Instructions.Cmp.Generated.RR.Triple
import X86Proofs.Instructions.Imul.Generated.RRImm8.Triple
import X86Proofs.Instructions.Inc.Generated.M.Triple
import X86Proofs.Instructions.Inc.Generated.R.Triple
import X86Proofs.Instructions.Lea.Generated.RM.Triple
import X86Proofs.Instructions.Lea.Triple
import X86Proofs.Instructions.Mov.Generated.M8R8.Triple
import X86Proofs.Instructions.Mov.Generated.MImm32C7.Triple
import X86Proofs.Instructions.Mov.Generated.R8Imm8.Triple
import X86Proofs.Instructions.Mov.Generated.RM.Triple
import X86Proofs.Instructions.Mov.Triple
import X86Proofs.Instructions.MovLoad.Triple
import X86Proofs.Instructions.MovStore.Triple
import X86Proofs.Instructions.Movzx.Generated.RM16.Triple
import X86Proofs.Instructions.Movzx.Generated.RM8.Triple
import X86Proofs.Instructions.Movzx.Generated.RR16.Triple
import X86Proofs.Instructions.Neg.Generated.R.Triple
import X86Proofs.Instructions.Or.Generated.R8.Triple
import X86Proofs.Instructions.Setcc.Generated.R8.Triple
import X86Proofs.Instructions.Shr.Generated.R.Triple
import X86Proofs.Instructions.Sub.Generated.Imm8.Triple
import X86Proofs.Instructions.Sub.Generated.RM.Triple
import X86Proofs.Instructions.Sub.Generated.RR.Triple
import X86Proofs.Instructions.Test.Generated.R8Imm8.Triple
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

def op205f18 : Op .validate :=
  reading 0x205f18 0x205f1d (.base 7 (.d8 0x10)) 8 [] (by
    intro r k root o h rd
    have b := rd.busData
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x205f1d
      (cmp_m64_imm8_effect_step_data 0x205f18 0x48 (by decide) (.base 7 (.d8 0x10)) (by decide) rfl rfl 0x40)
      (cmp_m64_imm8_effect_exact_data 0x205f18 0x48 (by decide) (.base 7 (.d8 0x10)) (by decide) rfl rfl 0x40)
      ⟨h.pc,b.limit,b⟩ b205f18 rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.flags,.rip] : List Component); simp) rfl))

def op205f1d : Op .validate :=
  ⟨0x205f1d,fun r k => if cc (stage r k) 2 then 0x206198 else 0x205f23,fun _ _ _ => True,[],by
    intro c r k root o h _
    have v := cond32 o h 2 0x275 _ rfl b205f1d (by decide)
    exact ⟨v.dest,trailStill v.still,fun j _ => v.regs j⟩⟩

def op205f23 : Op .validate :=
  straight 0x205f23 0x205f26 [13] (by
    intro r k root o h
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x205f26
      (mov_r64_r64_effect_step 0x205f23 0x49 0xf5 (by decide) rfl)
      (mov_r64_r64_effect_exact 0x205f23 0x49 0xf5 (by decide) rfl)
      h.pc b205f23 rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.reg 13,.rip] : List Component); simp; simpa using ne) rfl))

def op205f26 : Op .validate :=
  reading 0x205f26 0x205f29 (.base 7 .none) 4 [] (by
    intro r k root o h rd
    have b := rd.busData
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x205f29
      (cmp_m32_imm8_effect_step_data 0x205f26 (.base 7 .none) (by decide) rfl rfl 0x0)
      (cmp_m32_imm8_effect_exact_data 0x205f26 (.base 7 .none) (by decide) rfl rfl 0x0)
      ⟨h.pc,b.limit,b⟩ b205f26 rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.flags,.rip] : List Component); simp) rfl))

def op205f29 : Op .validate :=
  ⟨0x205f29,fun r k => if cc (stage r k) 4 then 0x205f4d else 0x205f2b,fun _ _ _ => True,[],by
    intro c r k root o h _
    have v := cond8 o h 4 0x22 _ rfl b205f29 (by decide)
    exact ⟨v.dest,trailStill v.still,fun j _ => v.regs j⟩⟩

def op205f2b : Op .validate :=
  straight 0x205f2b 0x205f2e [15] (by
    intro r k root o h
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x205f2e
      (mov_r64_r64_effect_step 0x205f2b 0x49 0xff (by decide) rfl)
      (mov_r64_r64_effect_exact 0x205f2b 0x49 0xff (by decide) rfl)
      h.pc b205f2b rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.reg 15,.rip] : List Component); simp; simpa using ne) rfl))

def op205f2e : Op .validate :=
  reading 0x205f2e 0x205f31 (.base 7 (.d8 0x4)) 4 [7] (by
    intro r k root o h rd
    have b := rd.busData
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x205f31
      (mov_r32_m32_low_effect_step_data 0x205f2e 7 (.base 7 (.d8 0x4)) (by decide) rfl rfl)
      (mov_r32_m32_low_effect_exact_data 0x205f2e 7 (.base 7 (.d8 0x4)) (by decide) rfl rfl)
      ⟨h.pc,b.limit,b⟩ b205f2e rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.reg 7,.rip] : List Component); simp; simpa using ne) rfl))

def op205f31 : Op .validate :=
  straight 0x205f31 0x205f36 [2] (by
    intro r k root o h
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x205f36
      (mov_r32_imm32_effect_step 0x205f31 0xba (by unfold MovImmOpcode; decide) 0x629580)
      (mov_r32_imm32_effect_exact 0x205f31 0xba (by unfold MovImmOpcode; decide) 0x629580)
      h.pc b205f31 rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.reg 2,.rip] : List Component); simp; simpa using ne) rfl))

def op205f36 : Op .validate :=
  straight 0x205f36 0x205f3b [1] (by
    intro r k root o h
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x205f3b
      (mov_r32_imm32_effect_step 0x205f36 0xb9 (by unfold MovImmOpcode; decide) 0x40)
      (mov_r32_imm32_effect_exact 0x205f36 0xb9 (by unfold MovImmOpcode; decide) 0x40)
      h.pc b205f36 rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.reg 1,.rip] : List Component); simp; simpa using ne) rfl))

def op205f3b : Op .validate :=
  straight 0x205f3b 0x205f3d [6] (by
    intro r k root o h
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x205f3d
      (xor_r32_r32_effect_step 0x205f3b 0xf6 rfl)
      (xor_r32_r32_effect_exact 0x205f3b 0xf6 rfl)
      h.pc b205f3b rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.reg 6,.flags,.rip] : List Component); simp; simpa using ne) rfl))

def op205f3d : Op .validate :=
  pushing 0x205f3d 0x203380 (fun _ _ => 0x205f42) (fun o h v => call o h rfl v 0xffffd43e b205f3d (by decide))

def op205f42 : Op .validate :=
  straight 0x205f42 0x205f46 [] (by
    intro r k root o h
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x205f46
      (cmp_r64_imm8_effect_step 0x205f42 0x48 0xf8 0x40 (by decide) rfl rfl)
      (cmp_r64_imm8_effect_exact 0x205f42 0x48 0xf8 0x40 (by decide) rfl rfl)
      h.pc b205f42 rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.flags,.rip] : List Component); simp) rfl))

def op205f46 : Op .validate :=
  ⟨0x205f46,fun r k => if cc (stage r k) 4 then 0x205f7e else 0x205f48,fun _ _ _ => True,[],by
    intro c r k root o h _
    have v := cond8 o h 4 0x36 _ rfl b205f46 (by decide)
    exact ⟨v.dest,trailStill v.still,fun j _ => v.regs j⟩⟩

def op205f48 : Op .validate :=
  straight 0x205f48 0x206198 [] (by
    intro r k root o h
    have v := jump32 o h 0x24b b205f48 (by decide)
    exact ⟨v.toNext,fun j _ => v.regs j⟩)

def op205f4d : Op .validate :=
  straight 0x205f4d 0x205f50 [15] (by
    intro r k root o h
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x205f50
      (mov_r64_r64_effect_step 0x205f4d 0x49 0xff (by decide) rfl)
      (mov_r64_r64_effect_exact 0x205f4d 0x49 0xff (by decide) rfl)
      h.pc b205f4d rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.reg 15,.rip] : List Component); simp; simpa using ne) rfl))

def op205f50 : Op .validate :=
  reading 0x205f50 0x205f54 (.base 7 (.d8 0x8)) 8 [0] (by
    intro r k root o h rd
    have b := rd.busData
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x205f54
      (mov_r64_m64_effect_step_data 0x205f50 0x48 (by decide) 0 (.base 7 (.d8 0x8)) (by decide) rfl rfl)
      (mov_r64_m64_effect_exact_data 0x205f50 0x48 (by decide) 0 (.base 7 (.d8 0x8)) (by decide) rfl rfl)
      ⟨h.pc,b.limit,b⟩ b205f50 rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.reg 0,.rip] : List Component); simp; simpa using ne) rfl))

def op205f54 : Op .validate :=
  straight 0x205f54 0x205f57 [1] (by
    intro r k root o h
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x205f57
      (mov_r64_r64_effect_step 0x205f54 0x48 0xc1 (by decide) rfl)
      (mov_r64_r64_effect_exact 0x205f54 0x48 0xc1 (by decide) rfl)
      h.pc b205f54 rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.reg 1,.rip] : List Component); simp; simpa using ne) rfl))

def op205f57 : Op .validate :=
  straight 0x205f57 0x205f5b [1] (by
    intro r k root o h
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x205f5b
      (shr_r64_imm8_effect_step 0x205f57 0x48 0xe9 0x20 (by decide) rfl rfl)
      (shr_r64_imm8_effect_exact 0x205f57 0x48 0xe9 0x20 (by decide) rfl rfl)
      h.pc b205f57 rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.reg 1,.flags,.rip] : List Component); simp; simpa using ne) rfl))

def op205f5b : Op .validate :=
  straight 0x205f5b 0x205f65 [6] (by
    intro r k root o h
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x205f65
      (mov_r64_imm64_effect_step 0x205f5b 0x48 0xbe (by decide) (by unfold MovImmOpcode; decide) 0xffff800000000000)
      (mov_r64_imm64_effect_exact 0x205f5b 0x48 0xbe (by decide) (by unfold MovImmOpcode; decide) 0xffff800000000000)
      h.pc b205f5b rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.reg 6,.rip] : List Component); simp; simpa using ne) rfl))

def op205f65 : Op .validate :=
  straight 0x205f65 0x205f68 [6] (by
    intro r k root o h
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x205f68
      (add_r64_r64_effect_step 0x205f65 0x48 0xc6 (by decide) rfl)
      (add_r64_r64_effect_exact 0x205f65 0x48 0xc6 (by decide) rfl)
      h.pc b205f65 rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.reg 6,.flags,.rip] : List Component); simp; simpa using ne) rfl))

def op205f68 : Op .validate :=
  straight 0x205f68 0x205f6b [] (by
    intro r k root o h
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x205f6b
      (test_r64_r64_effect_step 0x205f68 0x48 0xc9 (by decide) rfl)
      (test_r64_r64_effect_exact 0x205f68 0x48 0xc9 (by decide) rfl)
      h.pc b205f68 rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.flags,.rip] : List Component); simp) rfl))

def op205f6b : Op .validate :=
  straight 0x205f6b 0x205f6f [6] (by
    intro r k root o h
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x205f6f
      (cmov_r64_r64_effect_step 0x205f6b 4 0x48 (by decide) 0xf0 rfl (cc (stage r k) 4))
      (cmov_r64_r64_effect_exact 0x205f6b 4 0x48 (by decide) 0xf0 rfl (cc (stage r k) 4))
      ⟨h.pc,rfl⟩ b205f6b rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.reg 6,.rip] : List Component); simp; simpa using ne) rfl))

def op205f6f : Op .validate :=
  straight 0x205f6f 0x205f74 [7] (by
    intro r k root o h
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x205f74
      (mov_r32_imm32_effect_step 0x205f6f 0xbf (by unfold MovImmOpcode; decide) 0x629580)
      (mov_r32_imm32_effect_exact 0x205f6f 0xbf (by unfold MovImmOpcode; decide) 0x629580)
      h.pc b205f6f rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.reg 7,.rip] : List Component); simp; simpa using ne) rfl))

def op205f74 : Op .validate :=
  straight 0x205f74 0x205f79 [2] (by
    intro r k root o h
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x205f79
      (mov_r32_imm32_effect_step 0x205f74 0xba (by unfold MovImmOpcode; decide) 0x40)
      (mov_r32_imm32_effect_exact 0x205f74 0xba (by unfold MovImmOpcode; decide) 0x40)
      h.pc b205f74 rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.reg 2,.rip] : List Component); simp; simpa using ne) rfl))

def op205f79 : Op .validate :=
  pushing 0x205f79 0x206e60 (fun _ _ => 0x205f7e) (fun o h v => call o h rfl v 0xee2 b205f79 (by decide))

def op205f7e : Op .validate :=
  reading 0x205f7e 0x205f85 (.rip 0x4235fb) 1 [] (by
    intro r k root o h rd
    have b := rd.busData
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x205f85
      (cmp_m8_imm8_effect_step_data 0x205f7e (.rip 0x4235fb) (by decide) rfl rfl 0x7f)
      (cmp_m8_imm8_effect_exact_data 0x205f7e (.rip 0x4235fb) (by decide) rfl rfl 0x7f)
      ⟨h.pc,b.limit,b⟩ b205f7e rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.flags,.rip] : List Component); simp) rfl))

def op205f85 : Op .validate :=
  ⟨0x205f85,fun r k => if cc (stage r k) 5 then 0x206198 else 0x205f8b,fun _ _ _ => True,[],by
    intro c r k root o h _
    have v := cond32 o h 5 0x20d _ rfl b205f85 (by decide)
    exact ⟨v.dest,trailStill v.still,fun j _ => v.regs j⟩⟩

def op205f8b : Op .validate :=
  reading 0x205f8b 0x205f92 (.rip 0x4235ef) 1 [] (by
    intro r k root o h rd
    have b := rd.busData
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x205f92
      (cmp_m8_imm8_effect_step_data 0x205f8b (.rip 0x4235ef) (by decide) rfl rfl 0x45)
      (cmp_m8_imm8_effect_exact_data 0x205f8b (.rip 0x4235ef) (by decide) rfl rfl 0x45)
      ⟨h.pc,b.limit,b⟩ b205f8b rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.flags,.rip] : List Component); simp) rfl))

def op205f92 : Op .validate :=
  ⟨0x205f92,fun r k => if cc (stage r k) 5 then 0x206198 else 0x205f98,fun _ _ _ => True,[],by
    intro c r k root o h _
    have v := cond32 o h 5 0x200 _ rfl b205f92 (by decide)
    exact ⟨v.dest,trailStill v.still,fun j _ => v.regs j⟩⟩

def op205f98 : Op .validate :=
  reading 0x205f98 0x205f9f (.rip 0x4235e3) 1 [] (by
    intro r k root o h rd
    have b := rd.busData
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x205f9f
      (cmp_m8_imm8_effect_step_data 0x205f98 (.rip 0x4235e3) (by decide) rfl rfl 0x4c)
      (cmp_m8_imm8_effect_exact_data 0x205f98 (.rip 0x4235e3) (by decide) rfl rfl 0x4c)
      ⟨h.pc,b.limit,b⟩ b205f98 rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.flags,.rip] : List Component); simp) rfl))

def op205f9f : Op .validate :=
  ⟨0x205f9f,fun r k => if cc (stage r k) 5 then 0x206198 else 0x205fa5,fun _ _ _ => True,[],by
    intro c r k root o h _
    have v := cond32 o h 5 0x1f3 _ rfl b205f9f (by decide)
    exact ⟨v.dest,trailStill v.still,fun j _ => v.regs j⟩⟩

def op205fa5 : Op .validate :=
  reading 0x205fa5 0x205fac (.rip 0x4235d7) 1 [] (by
    intro r k root o h rd
    have b := rd.busData
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x205fac
      (cmp_m8_imm8_effect_step_data 0x205fa5 (.rip 0x4235d7) (by decide) rfl rfl 0x46)
      (cmp_m8_imm8_effect_exact_data 0x205fa5 (.rip 0x4235d7) (by decide) rfl rfl 0x46)
      ⟨h.pc,b.limit,b⟩ b205fa5 rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.flags,.rip] : List Component); simp) rfl))

def op205fac : Op .validate :=
  ⟨0x205fac,fun r k => if cc (stage r k) 5 then 0x206198 else 0x205fb2,fun _ _ _ => True,[],by
    intro c r k root o h _
    have v := cond32 o h 5 0x1e6 _ rfl b205fac (by decide)
    exact ⟨v.dest,trailStill v.still,fun j _ => v.regs j⟩⟩

def op205fb2 : Op .validate :=
  reading 0x205fb2 0x205fb9 (.rip 0x4235cb) 1 [] (by
    intro r k root o h rd
    have b := rd.busData
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x205fb9
      (cmp_m8_imm8_effect_step_data 0x205fb2 (.rip 0x4235cb) (by decide) rfl rfl 0x2)
      (cmp_m8_imm8_effect_exact_data 0x205fb2 (.rip 0x4235cb) (by decide) rfl rfl 0x2)
      ⟨h.pc,b.limit,b⟩ b205fb2 rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.flags,.rip] : List Component); simp) rfl))

def op205fb9 : Op .validate :=
  ⟨0x205fb9,fun r k => if cc (stage r k) 5 then 0x206198 else 0x205fbf,fun _ _ _ => True,[],by
    intro c r k root o h _
    have v := cond32 o h 5 0x1d9 _ rfl b205fb9 (by decide)
    exact ⟨v.dest,trailStill v.still,fun j _ => v.regs j⟩⟩

def op205fbf : Op .validate :=
  reading 0x205fbf 0x205fc6 (.rip 0x4235bf) 1 [] (by
    intro r k root o h rd
    have b := rd.busData
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x205fc6
      (cmp_m8_imm8_effect_step_data 0x205fbf (.rip 0x4235bf) (by decide) rfl rfl 0x1)
      (cmp_m8_imm8_effect_exact_data 0x205fbf (.rip 0x4235bf) (by decide) rfl rfl 0x1)
      ⟨h.pc,b.limit,b⟩ b205fbf rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.flags,.rip] : List Component); simp) rfl))

def op205fc6 : Op .validate :=
  ⟨0x205fc6,fun r k => if cc (stage r k) 5 then 0x206198 else 0x205fcc,fun _ _ _ => True,[],by
    intro c r k root o h _
    have v := cond32 o h 5 0x1cc _ rfl b205fc6 (by decide)
    exact ⟨v.dest,trailStill v.still,fun j _ => v.regs j⟩⟩

def op205fcc : Op .validate :=
  reading 0x205fcc 0x205fd4 (.rip 0x4235bc) 2 [] (by
    intro r k root o h rd
    have b := rd.busData
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x205fd4
      (cmp_m16_imm8_effect_step_data 0x205fcc (.rip 0x4235bc) (by decide) rfl rfl 0x2)
      (cmp_m16_imm8_effect_exact_data 0x205fcc (.rip 0x4235bc) (by decide) rfl rfl 0x2)
      ⟨h.pc,b.limit,b⟩ b205fcc rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.flags,.rip] : List Component); simp) rfl))

def op205fd4 : Op .validate :=
  ⟨0x205fd4,fun r k => if cc (stage r k) 5 then 0x206198 else 0x205fda,fun _ _ _ => True,[],by
    intro c r k root o h _
    have v := cond32 o h 5 0x1be _ rfl b205fd4 (by decide)
    exact ⟨v.dest,trailStill v.still,fun j _ => v.regs j⟩⟩

def op205fda : Op .validate :=
  reading 0x205fda 0x205fe2 (.rip 0x4235b0) 2 [] (by
    intro r k root o h rd
    have b := rd.busData
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x205fe2
      (cmp_m16_imm8_effect_step_data 0x205fda (.rip 0x4235b0) (by decide) rfl rfl 0x3e)
      (cmp_m16_imm8_effect_exact_data 0x205fda (.rip 0x4235b0) (by decide) rfl rfl 0x3e)
      ⟨h.pc,b.limit,b⟩ b205fda rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.flags,.rip] : List Component); simp) rfl))

def op205fe2 : Op .validate :=
  ⟨0x205fe2,fun r k => if cc (stage r k) 5 then 0x206198 else 0x205fe8,fun _ _ _ => True,[],by
    intro c r k root o h _
    have v := cond32 o h 5 0x1b0 _ rfl b205fe2 (by decide)
    exact ⟨v.dest,trailStill v.still,fun j _ => v.regs j⟩⟩

def op205fe8 : Op .validate :=
  reading 0x205fe8 0x205ff0 (.rip 0x4235c6) 2 [] (by
    intro r k root o h rd
    have b := rd.busData
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x205ff0
      (cmp_m16_imm8_effect_step_data 0x205fe8 (.rip 0x4235c6) (by decide) rfl rfl 0x38)
      (cmp_m16_imm8_effect_exact_data 0x205fe8 (.rip 0x4235c6) (by decide) rfl rfl 0x38)
      ⟨h.pc,b.limit,b⟩ b205fe8 rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.flags,.rip] : List Component); simp) rfl))

def op205ff0 : Op .validate :=
  ⟨0x205ff0,fun r k => if cc (stage r k) 5 then 0x206198 else 0x205ff6,fun _ _ _ => True,[],by
    intro c r k root o h _
    have v := cond32 o h 5 0x1a2 _ rfl b205ff0 (by decide)
    exact ⟨v.dest,trailStill v.still,fun j _ => v.regs j⟩⟩

def op205ff6 : Op .validate :=
  reading 0x205ff6 0x205ffe (.rip 0x4235ba) 2 [14] (by
    intro r k root o h rd
    have b := rd.busData
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x205ffe
      (movzx_r32_m16_rex_effect_step_data 0x205ff6 0x44 (by decide) 6 (.rip 0x4235ba) (by decide) rfl rfl)
      (movzx_r32_m16_rex_effect_exact_data 0x205ff6 0x44 (by decide) 6 (.rip 0x4235ba) (by decide) rfl rfl)
      ⟨h.pc,b.limit,b⟩ b205ff6 rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.reg 14,.rip] : List Component); simp; simpa using ne) rfl))

def op205ffe : Op .validate :=
  straight 0x205ffe 0x206002 [0] (by
    intro r k root o h
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x206002
      (lea_r32_rex_effect_step 0x205ffe 0x41 (by decide) 0 (.base 14 (.d8 0xef)) (by decide) rfl rfl)
      (lea_r32_rex_effect_exact 0x205ffe 0x41 (by decide) 0 (.base 14 (.d8 0xef)) (by decide) rfl rfl)
      h.pc b205ffe rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.reg 0,.rip] : List Component); simp; simpa using ne) rfl))

def op206002 : Op .validate :=
  straight 0x206002 0x206006 [] (by
    intro r k root o h
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x206006
      (cmp_r16_imm8_effect_step 0x206002 0xf8 0xf0 rfl rfl)
      (cmp_r16_imm8_effect_exact 0x206002 0xf8 0xf0 rfl rfl)
      h.pc b206002 rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.flags,.rip] : List Component); simp) rfl))

def op206006 : Op .validate :=
  ⟨0x206006,fun r k => if cc (stage r k) 2 then 0x206198 else 0x20600c,fun _ _ _ => True,[],by
    intro c r k root o h _
    have v := cond32 o h 2 0x18c _ rfl b206006 (by decide)
    exact ⟨v.dest,trailStill v.still,fun j _ => v.regs j⟩⟩

def op20600c : Op .validate :=
  straight 0x20600c 0x206011 [7] (by
    intro r k root o h
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x206011
      (mov_r32_imm32_effect_step 0x20600c 0xbf (by unfold MovImmOpcode; decide) 0x6295a0)
      (mov_r32_imm32_effect_exact 0x20600c 0xbf (by unfold MovImmOpcode; decide) 0x6295a0)
      h.pc b20600c rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.reg 7,.rip] : List Component); simp; simpa using ne) rfl))

def op206011 : Op .validate :=
  pushing 0x206011 0x206240 (fun _ _ => 0x206016) (fun o h v => call o h rfl v 0x22a b206011 (by decide))

def op206016 : Op .validate :=
  straight 0x206016 0x20601a [1] (by
    intro r k root o h
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x20601a
      (imul_r32_r32_imm8_rex_effect_step 0x206016 0x41 (by decide) 0xce rfl 0x38)
      (imul_r32_r32_imm8_rex_effect_exact 0x206016 0x41 (by decide) 0xce rfl 0x38)
      h.pc b206016 rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.reg 1,.flags,.rip] : List Component); simp; simpa using ne) rfl))

def op20601a : Op .validate :=
  straight 0x20601a 0x20601d [1] (by
    intro r k root o h
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x20601d
      (movzx_r32_r16_effect_step 0x20601a 0xc9 rfl)
      (movzx_r32_r16_effect_exact 0x20601a 0xc9 rfl)
      h.pc b20601a rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.reg 1,.rip] : List Component); simp; simpa using ne) rfl))

def op20601d : Op .validate :=
  straight 0x20601d 0x206022 [2] (by
    intro r k root o h
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x206022
      (mov_r32_imm32_effect_step 0x20601d 0xba (by unfold MovImmOpcode; decide) 0x6295c0)
      (mov_r32_imm32_effect_exact 0x20601d 0xba (by unfold MovImmOpcode; decide) 0x6295c0)
      h.pc b20601d rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.reg 2,.rip] : List Component); simp; simpa using ne) rfl))

def op206022 : Op .validate :=
  straight 0x206022 0x206025 [7] (by
    intro r k root o h
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x206025
      (mov_r64_r64_effect_step 0x206022 0x4c 0xff (by decide) rfl)
      (mov_r64_r64_effect_exact 0x206022 0x4c 0xff (by decide) rfl)
      h.pc b206022 rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.reg 7,.rip] : List Component); simp; simpa using ne) rfl))

def op206025 : Op .validate :=
  straight 0x206025 0x206028 [6] (by
    intro r k root o h
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x206028
      (mov_r64_r64_effect_step 0x206025 0x48 0xc6 (by decide) rfl)
      (mov_r64_r64_effect_exact 0x206025 0x48 0xc6 (by decide) rfl)
      h.pc b206025 rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.reg 6,.rip] : List Component); simp; simpa using ne) rfl))

def op206028 : Op .validate :=
  pushing 0x206028 0x2061b0 (fun _ _ => 0x20602d) (fun o h v => call o h rfl v 0x183 b206028 (by decide))

def op20602d : Op .validate :=
  straight 0x20602d 0x206030 [] (by
    intro r k root o h
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x206030
      (test_r64_r64_effect_step 0x20602d 0x48 0xc0 (by decide) rfl)
      (test_r64_r64_effect_exact 0x20602d 0x48 0xc0 (by decide) rfl)
      h.pc b20602d rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.flags,.rip] : List Component); simp) rfl))

def op206030 : Op .validate :=
  ⟨0x206030,fun r k => if cc (stage r k) 5 then 0x206198 else 0x206036,fun _ _ _ => True,[],by
    intro c r k root o h _
    have v := cond32 o h 5 0x162 _ rfl b206030 (by decide)
    exact ⟨v.dest,trailStill v.still,fun j _ => v.regs j⟩⟩

def op206036 : Op .validate :=
  straight 0x206036 0x20603b [7] (by
    intro r k root o h
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x20603b
      (mov_r32_imm32_effect_step 0x206036 0xbf (by unfold MovImmOpcode; decide) 0x629598)
      (mov_r32_imm32_effect_exact 0x206036 0xbf (by unfold MovImmOpcode; decide) 0x629598)
      h.pc b206036 rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.reg 7,.rip] : List Component); simp; simpa using ne) rfl))

def op20603b : Op .validate :=
  pushing 0x20603b 0x206240 (fun _ _ => 0x206040) (fun o h v => call o h rfl v 0x200 b20603b (by decide))

def op206040 : Op .validate :=
  writing 0x206040 0x206044 (.base 5 (.d8 0xb8)) 8 frame (by
    intro c r k gd y hy
    exact frameRange gd 72 8 (by decide) (by decide) y (by
      change area (R r k 5 + (0xb8#8).signExtend 64) 8 y at hy
      rw [BitVec.sub_eq_add_neg]
      exact hy)) (by
    intro r k root o h wr hi
    obtain ⟨d,_,_,_,regs,f⟩ := Trap.store64Step o h 0x48 (by decide) (.base 5 (.d8 0xb8)) (by decide) rfl rfl 0 b206040 rfl wr hi
    exact ⟨d,f,regs⟩)

def op206044 : Op .validate :=
  straight 0x206044 0x206048 [] (by
    intro r k root o h
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x206048
      (test_r16_r16_rex_effect_step 0x206044 0x45 0xf6 (by decide) rfl)
      (test_r16_r16_rex_effect_exact 0x206044 0x45 0xf6 (by decide) rfl)
      h.pc b206044 rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.flags,.rip] : List Component); simp) rfl))

def op206048 : Op .validate :=
  straight 0x206048 0x20604c [7] (by
    intro r k root o h
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x20604c
      (setcc_r8_rex_effect_step 0x206048 5 0x40 (by decide) 0xc7 rfl (cc (stage r k) 5))
      (setcc_r8_rex_effect_exact 0x206048 5 0x40 (by decide) 0xc7 rfl (cc (stage r k) 5))
      ⟨h.pc,rfl⟩ b206048 rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.reg 7,.rip] : List Component); simp; simpa using ne) rfl))

def op20604c : Op .validate :=
  ⟨0x20604c,fun r k => if cc (stage r k) 4 then 0x20617b else 0x206052,fun _ _ _ => True,[],by
    intro c r k root o h _
    have v := cond32 o h 4 0x129 _ rfl b20604c (by decide)
    exact ⟨v.dest,trailStill v.still,fun j _ => v.regs j⟩⟩

def op206052 : Op .validate :=
  straight 0x206052 0x206054 [0] (by
    intro r k root o h
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x206054
      (xor_r32_r32_effect_step 0x206052 0xc0 rfl)
      (xor_r32_r32_effect_exact 0x206052 0xc0 rfl)
      h.pc b206052 rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.reg 0,.flags,.rip] : List Component); simp; simpa using ne) rfl))

def op206054 : Op .validate :=
  writing 0x206054 0x206058 (.base 5 (.d8 0xc8)) 8 frame (by
    intro c r k gd y hy
    exact frameRange gd 56 8 (by decide) (by decide) y (by
      change area (R r k 5 + (0xc8#8).signExtend 64) 8 y at hy
      rw [BitVec.sub_eq_add_neg]
      exact hy)) (by
    intro r k root o h wr hi
    obtain ⟨d,_,_,_,regs,f⟩ := Trap.store64Step o h 0x48 (by decide) (.base 5 (.d8 0xc8)) (by decide) rfl rfl 0 b206054 rfl wr hi
    exact ⟨d,f,regs⟩)

def op206058 : Op .validate :=
  writing 0x206058 0x20605c (.base 5 (.d8 0x98)) 8 frame (by
    intro c r k gd y hy
    exact frameRange gd 104 8 (by decide) (by decide) y (by
      change area (R r k 5 + (0x98#8).signExtend 64) 8 y at hy
      rw [BitVec.sub_eq_add_neg]
      exact hy)) (by
    intro r k root o h wr hi
    obtain ⟨d,_,_,_,regs,f⟩ := Trap.store64Step o h 0x4c (by decide) (.base 5 (.d8 0x98)) (by decide) rfl rfl 6 b206058 rfl wr hi
    exact ⟨d,f,regs⟩)

def op20605c : Op .validate :=
  straight 0x20605c 0x206060 [6] (by
    intro r k root o h
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x206060
      (movzx_r32_r16_rex_effect_step 0x20605c 0x41 (by decide) 0xf6 rfl)
      (movzx_r32_r16_rex_effect_exact 0x20605c 0x41 (by decide) 0xf6 rfl)
      h.pc b20605c rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.reg 6,.rip] : List Component); simp; simpa using ne) rfl))

def op206060 : Op .validate :=
  straight 0x206060 0x206063 [8] (by
    intro r k root o h
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x206063
      (mov_r64_r64_effect_step 0x206060 0x49 0xf0 (by decide) rfl)
      (mov_r64_r64_effect_exact 0x206060 0x49 0xf0 (by decide) rfl)
      h.pc b206060 rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.reg 8,.rip] : List Component); simp; simpa using ne) rfl))

def op206063 : Op .validate :=
  straight 0x206063 0x206066 [8] (by
    intro r k root o h
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x206066
      (neg_r64_effect_step 0x206063 0x49 0xd8 (by decide) rfl rfl)
      (neg_r64_effect_exact 0x206063 0x49 0xd8 (by decide) rfl rfl)
      h.pc b206063 rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.reg 8,.flags,.rip] : List Component); simp; simpa using ne) rfl))

def op206066 : Op .validate :=
  straight 0x206066 0x20606c [12] (by
    intro r k root o h
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x20606c
      (mov_r32_imm32_rex_effect_step 0x206066 0x41 0xbc (by decide) (by unfold MovImmOpcode; decide) 0x6295c0)
      (mov_r32_imm32_rex_effect_exact 0x206066 0x41 0xbc (by decide) (by unfold MovImmOpcode; decide) 0x6295c0)
      h.pc b206066 rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.reg 12,.rip] : List Component); simp; simpa using ne) rfl))

def op20606c : Op .validate :=
  straight 0x20606c 0x206072 [14] (by
    intro r k root o h
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x206072
      (mov_r32_imm32_rex_effect_step 0x20606c 0x41 0xbe (by decide) (by unfold MovImmOpcode; decide) 0x1)
      (mov_r32_imm32_rex_effect_exact 0x20606c 0x41 0xbe (by decide) (by unfold MovImmOpcode; decide) 0x1)
      h.pc b20606c rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.reg 14,.rip] : List Component); simp; simpa using ne) rfl))

def op206072 : Op .validate :=
  straight 0x206072 0x206074 [0] (by
    intro r k root o h
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x206074
      (xor_r32_r32_effect_step 0x206072 0xc0 rfl)
      (xor_r32_r32_effect_exact 0x206072 0xc0 rfl)
      h.pc b206072 rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.reg 0,.flags,.rip] : List Component); simp; simpa using ne) rfl))

def op206074 : Op .validate :=
  writing 0x206074 0x206078 (.base 5 (.d8 0xc0)) 8 frame (by
    intro c r k gd y hy
    exact frameRange gd 64 8 (by decide) (by decide) y (by
      change area (R r k 5 + (0xc0#8).signExtend 64) 8 y at hy
      rw [BitVec.sub_eq_add_neg]
      exact hy)) (by
    intro r k root o h wr hi
    obtain ⟨d,_,_,_,regs,f⟩ := Trap.store64Step o h 0x48 (by decide) (.base 5 (.d8 0xc0)) (by decide) rfl rfl 0 b206074 rfl wr hi
    exact ⟨d,f,regs⟩)

def op206078 : Op .validate :=
  writing 0x206078 0x20607f (.base 5 (.d8 0xd0)) 4 frame (by
    intro c r k gd y hy
    exact frameRange gd 48 4 (by decide) (by decide) y (by
      change area (R r k 5 + (0xd0#8).signExtend 64) 4 y at hy
      rw [BitVec.sub_eq_add_neg]
      exact hy)) (by
    intro r k root o h wr hi
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    let addr := (show AddrMode from (.base 5 (.d8 0xd0))).addr (stage r k) 0x20607f
    have w : Writable (stage r k).external.ram addr 4 := by rw [stage_ram]; exact wr
    obtain ⟨_,st⟩ := store h 0x20607f (0x0#32) w
      (mov_m32_imm32_effect_step_data 0x206078 (.base 5 (.d8 0xd0)) (by decide) rfl rfl 0x0)
      (mov_m32_imm32_effect_exact_data 0x206078 (.base 5 (.d8 0xd0)) (by decide) rfl rfl 0x0)
      ⟨h.pc,w.valid root⟩ b206078 (Lift.applyWrites_mem_external _ _ _) rfl
      (by intro j; change _ ∉ [Component.mem _ _,.rip]; simp)
    exact rangeStore o h.covered st hi)

def op20607f : Op .validate :=
  straight 0x20607f 0x206082 [0] (by
    intro r k root o h
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x206082
      (mov_r64_r64_effect_step 0x20607f 0x4c 0xe8 (by decide) rfl)
      (mov_r64_r64_effect_exact 0x20607f 0x4c 0xe8 (by decide) rfl)
      h.pc b20607f rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.reg 0,.rip] : List Component); simp; simpa using ne) rfl))

def op206082 : Op .validate :=
  writing 0x206082 0x206086 (.base 5 (.d8 0x90)) 8 frame (by
    intro c r k gd y hy
    exact frameRange gd 112 8 (by decide) (by decide) y (by
      change area (R r k 5 + (0x90#8).signExtend 64) 8 y at hy
      rw [BitVec.sub_eq_add_neg]
      exact hy)) (by
    intro r k root o h wr hi
    obtain ⟨d,_,_,_,regs,f⟩ := Trap.store64Step o h 0x4c (by decide) (.base 5 (.d8 0x90)) (by decide) rfl rfl 7 b206082 rfl wr hi
    exact ⟨d,f,regs⟩)

def op206086 : Op .validate :=
  writing 0x206086 0x20608a (.base 5 (.d8 0xa8)) 8 frame (by
    intro c r k gd y hy
    exact frameRange gd 88 8 (by decide) (by decide) y (by
      change area (R r k 5 + (0xa8#8).signExtend 64) 8 y at hy
      rw [BitVec.sub_eq_add_neg]
      exact hy)) (by
    intro r k root o h wr hi
    obtain ⟨d,_,_,_,regs,f⟩ := Trap.store64Step o h 0x48 (by decide) (.base 5 (.d8 0xa8)) (by decide) rfl rfl 6 b206086 rfl wr hi
    exact ⟨d,f,regs⟩)

def op20608a : Op .validate :=
  writing 0x20608a 0x20608e (.base 5 (.d8 0xb0)) 8 frame (by
    intro c r k gd y hy
    exact frameRange gd 80 8 (by decide) (by decide) y (by
      change area (R r k 5 + (0xb0#8).signExtend 64) 8 y at hy
      rw [BitVec.sub_eq_add_neg]
      exact hy)) (by
    intro r k root o h wr hi
    obtain ⟨d,_,_,_,regs,f⟩ := Trap.store64Step o h 0x4c (by decide) (.base 5 (.d8 0xb0)) (by decide) rfl rfl 0 b20608a rfl wr hi
    exact ⟨d,f,regs⟩)

def op20608e : Op .validate :=
  reading 0x20608e 0x206092 (.sib 12 none 0 .none) 4 [2] (by
    intro r k root o h rd
    have b := rd.busData
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x206092
      (mov_r32_m32_effect_step_data 0x20608e 0x41 (by decide) 2 (.sib 12 none 0 .none) (by decide) rfl rfl)
      (mov_r32_m32_effect_exact_data 0x20608e 0x41 (by decide) 2 (.sib 12 none 0 .none) (by decide) rfl rfl)
      ⟨h.pc,b.limit,b⟩ b20608e rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.reg 2,.rip] : List Component); simp; simpa using ne) rfl))

def op206092 : Op .validate :=
  straight 0x206092 0x206094 [1] (by
    intro r k root o h
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x206094
      (mov_r32_r32_effect_step 0x206092 0xd1 rfl)
      (mov_r32_r32_effect_exact 0x206092 0xd1 rfl)
      h.pc b206092 rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.reg 1,.rip] : List Component); simp; simpa using ne) rfl))

def op206094 : Op .validate :=
  straight 0x206094 0x206097 [1] (by
    intro r k root o h
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x206097
      (and_r32_imm8_effect_step 0x206094 0xe1 0xfe rfl rfl)
      (and_r32_imm8_effect_exact 0x206094 0xe1 0xfe rfl rfl)
      h.pc b206094 rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.reg 1,.flags,.rip] : List Component); simp; simpa using ne) rfl))

def op206097 : Op .validate :=
  straight 0x206097 0x20609a [] (by
    intro r k root o h
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x20609a
      (cmp_r32_imm8_effect_step 0x206097 0xf9 0x2 rfl rfl)
      (cmp_r32_imm8_effect_exact 0x206097 0xf9 0x2 rfl rfl)
      h.pc b206097 rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.flags,.rip] : List Component); simp) rfl))

def op20609a : Op .validate :=
  ⟨0x20609a,fun r k => if cc (stage r k) 5 then 0x2060a6 else 0x20609c,fun _ _ _ => True,[],by
    intro c r k root o h _
    have v := cond8 o h 5 0xa _ rfl b20609a (by decide)
    exact ⟨v.dest,trailStill v.still,fun j _ => v.regs j⟩⟩

def op20609c : Op .validate :=
  straight 0x20609c 0x2060a1 [1] (by
    intro r k root o h
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x2060a1
      (mov_r32_imm32_effect_step 0x20609c 0xb9 (by unfold MovImmOpcode; decide) 0x1)
      (mov_r32_imm32_effect_exact 0x20609c 0xb9 (by unfold MovImmOpcode; decide) 0x1)
      h.pc b20609c rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.reg 1,.rip] : List Component); simp; simpa using ne) rfl))

def op2060a1 : Op .validate :=
  straight 0x2060a1 0x20612c [] (by
    intro r k root o h
    have v := jump32 o h 0x86 b2060a1 (by decide)
    exact ⟨v.toNext,fun j _ => v.regs j⟩)

def op2060a6 : Op .validate :=
  straight 0x2060a6 0x2060ab [1] (by
    intro r k root o h
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x2060ab
      (mov_r32_imm32_effect_step 0x2060a6 0xb9 (by unfold MovImmOpcode; decide) 0x4)
      (mov_r32_imm32_effect_exact 0x2060a6 0xb9 (by unfold MovImmOpcode; decide) 0x4)
      h.pc b2060a6 rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.reg 1,.rip] : List Component); simp; simpa using ne) rfl))

def op2060ab : Op .validate :=
  straight 0x2060ab 0x2060ae [] (by
    intro r k root o h
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x2060ae
      (cmp_r32_imm8_effect_step 0x2060ab 0xfa 0x1 rfl rfl)
      (cmp_r32_imm8_effect_exact 0x2060ab 0xfa 0x1 rfl rfl)
      h.pc b2060ab rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.flags,.rip] : List Component); simp) rfl))

def op2060ae : Op .validate :=
  ⟨0x2060ae,fun r k => if cc (stage r k) 5 then 0x20612c else 0x2060b0,fun _ _ _ => True,[],by
    intro c r k root o h _
    have v := cond8 o h 5 0x7c _ rfl b2060ae (by decide)
    exact ⟨v.dest,trailStill v.still,fun j _ => v.regs j⟩⟩

def op2060b0 : Op .validate :=
  writing 0x2060b0 0x2060b4 (.base 5 (.d8 0xd7)) 1 frame (by
    intro c r k gd y hy
    exact frameRange gd 41 1 (by decide) (by decide) y (by
      change area (R r k 5 + (0xd7#8).signExtend 64) 1 y at hy
      rw [BitVec.sub_eq_add_neg]
      exact hy)) (by
    intro r k root o h wr hi
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    let addr := (show AddrMode from (.base 5 (.d8 0xd7))).addr (stage r k) 0x2060b4
    have w : Writable (stage r k).external.ram addr 1 := by rw [stage_ram]; exact wr
    obtain ⟨_,st⟩ := store h 0x2060b4 ((R r k 7).setWidth 8) w
      (mov_m8_r8_rex_effect_step_data 0x2060b0 0x40 (by decide) 7 (.base 5 (.d8 0xd7)) (by decide) rfl rfl)
      (mov_m8_r8_rex_effect_exact_data 0x2060b0 0x40 (by decide) 7 (.base 5 (.d8 0xd7)) (by decide) rfl rfl)
      ⟨h.pc,w.valid root⟩ b2060b0 (Lift.applyWrites_mem_external _ _ _) rfl
      (by intro j; change _ ∉ [Component.mem _ _,.rip]; simp)
    exact rangeStore o h.covered st hi)

def op2060b4 : Op .validate :=
  writing 0x2060b4 0x2060bc (.base 5 (.d8 0xa0)) 8 frame (by
    intro c r k gd y hy
    exact frameRange gd 96 8 (by decide) (by decide) y (by
      change area (R r k 5 + (0xa0#8).signExtend 64) 8 y at hy
      rw [BitVec.sub_eq_add_neg]
      exact hy)) (by
    intro r k root o h wr hi
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    let addr := (show AddrMode from (.base 5 (.d8 0xa0))).addr (stage r k) 0x2060bc
    have w : Writable (stage r k).external.ram addr 8 := by rw [stage_ram]; exact wr
    obtain ⟨_,st⟩ := store h 0x2060bc ((0x0#32).signExtend 64) w
      (mov_m64_imm32_effect_step_data 0x2060b4 0x48 (by decide) (.base 5 (.d8 0xa0)) (by decide) rfl rfl 0x0)
      (mov_m64_imm32_effect_exact_data 0x2060b4 0x48 (by decide) (.base 5 (.d8 0xa0)) (by decide) rfl rfl 0x0)
      ⟨h.pc,w.valid root⟩ b2060b4 (Lift.applyWrites_mem_external _ _ _) rfl
      (by intro j; change _ ∉ [Component.mem _ _,.rip]; simp)
    exact rangeStore o h.covered st hi)

def op2060bc : Op .validate :=
  reading 0x2060bc 0x2060c0 (.base 15 (.d8 0x10)) 8 [6] (by
    intro r k root o h rd
    have b := rd.busData
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x2060c0
      (mov_r64_m64_effect_step_data 0x2060bc 0x49 (by decide) 6 (.base 15 (.d8 0x10)) (by decide) rfl rfl)
      (mov_r64_m64_effect_exact_data 0x2060bc 0x49 (by decide) 6 (.base 15 (.d8 0x10)) (by decide) rfl rfl)
      ⟨h.pc,b.limit,b⟩ b2060bc rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.reg 6,.rip] : List Component); simp; simpa using ne) rfl))

def op2060c0 : Op .validate :=
  straight 0x2060c0 0x2060c3 [7] (by
    intro r k root o h
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x2060c3
      (mov_r64_r64_effect_step 0x2060c0 0x4c 0xe7 (by decide) rfl)
      (mov_r64_r64_effect_exact 0x2060c0 0x4c 0xe7 (by decide) rfl)
      h.pc b2060c0 rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.reg 7,.rip] : List Component); simp; simpa using ne) rfl))

def op2060c3 : Op .validate :=
  straight 0x2060c3 0x2060c7 [2] (by
    intro r k root o h
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x2060c7
      (lea_r64_effect_step 0x2060c3 0x48 (by decide) 2 (.base 5 (.d8 0xa0)) (by decide) rfl rfl)
      (lea_r64_effect_exact 0x2060c3 0x48 (by decide) 2 (.base 5 (.d8 0xa0)) (by decide) rfl rfl)
      h.pc b2060c3 rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.reg 2,.rip] : List Component); simp; simpa using ne) rfl))

def op2060c7 : Op .validate :=
  pushing 0x2060c7 0x206250 (fun _ _ => 0x2060cc) (fun o h v => call o h rfl v 0x184 b2060c7 (by decide))

def op2060cc : Op .validate :=
  straight 0x2060cc 0x2060d1 [1] (by
    intro r k root o h
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x2060d1
      (mov_r32_imm32_effect_step 0x2060cc 0xb9 (by unfold MovImmOpcode; decide) 0x1)
      (mov_r32_imm32_effect_exact 0x2060cc 0xb9 (by unfold MovImmOpcode; decide) 0x1)
      h.pc b2060cc rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.reg 1,.rip] : List Component); simp; simpa using ne) rfl))

def op2060d1 : Op .validate :=
  straight 0x2060d1 0x2060d4 [] (by
    intro r k root o h
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x2060d4
      (test_r64_r64_effect_step 0x2060d1 0x48 0xc0 (by decide) rfl)
      (test_r64_r64_effect_exact 0x2060d1 0x48 0xc0 (by decide) rfl)
      h.pc b2060d1 rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.flags,.rip] : List Component); simp) rfl))

def op2060d4 : Op .validate :=
  ⟨0x2060d4,fun r k => if cc (stage r k) 5 then 0x206119 else 0x2060d6,fun _ _ _ => True,[],by
    intro c r k root o h _
    have v := cond8 o h 5 0x43 _ rfl b2060d4 (by decide)
    exact ⟨v.dest,trailStill v.still,fun j _ => v.regs j⟩⟩

def op2060d6 : Op .validate :=
  straight 0x2060d6 0x2060db [7] (by
    intro r k root o h
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x2060db
      (lea_r64_effect_step 0x2060d6 0x49 (by decide) 7 (.sib 12 none 0 (.d8 0x10)) (by decide) rfl rfl)
      (lea_r64_effect_exact 0x2060d6 0x49 (by decide) 7 (.sib 12 none 0 (.d8 0x10)) (by decide) rfl rfl)
      h.pc b2060d6 rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.reg 7,.rip] : List Component); simp; simpa using ne) rfl))

def op2060db : Op .validate :=
  pushing 0x2060db 0x206240 (fun _ _ => 0x2060e0) (fun o h v => call o h rfl v 0x160 b2060db (by decide))

def op2060e0 : Op .validate :=
  reading 0x2060e0 0x2060e4 (.base 5 (.d8 0xa0)) 8 [1] (by
    intro r k root o h rd
    have b := rd.busData
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x2060e4
      (mov_r64_m64_effect_step_data 0x2060e0 0x48 (by decide) 1 (.base 5 (.d8 0xa0)) (by decide) rfl rfl)
      (mov_r64_m64_effect_exact_data 0x2060e0 0x48 (by decide) 1 (.base 5 (.d8 0xa0)) (by decide) rfl rfl)
      ⟨h.pc,b.limit,b⟩ b2060e0 rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.reg 1,.rip] : List Component); simp; simpa using ne) rfl))

def op2060e4 : Op .validate :=
  reading 0x2060e4 0x2060e8 (.base 5 (.d8 0xb8)) 8 [6] (by
    intro r k root o h rd
    have b := rd.busData
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x2060e8
      (mov_r64_m64_effect_step_data 0x2060e4 0x48 (by decide) 6 (.base 5 (.d8 0xb8)) (by decide) rfl rfl)
      (mov_r64_m64_effect_exact_data 0x2060e4 0x48 (by decide) 6 (.base 5 (.d8 0xb8)) (by decide) rfl rfl)
      ⟨h.pc,b.limit,b⟩ b2060e4 rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.reg 6,.rip] : List Component); simp; simpa using ne) rfl))

def op2060e8 : Op .validate :=
  straight 0x2060e8 0x2060eb [] (by
    intro r k root o h
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x2060eb
      (cmp_r64_r64_effect_step 0x2060e8 0x48 0xce (by decide) rfl)
      (cmp_r64_r64_effect_exact 0x2060e8 0x48 0xce (by decide) rfl)
      h.pc b2060e8 rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.flags,.rip] : List Component); simp) rfl))

def op2060eb : Op .validate :=
  reading 0x2060eb 0x2060ef (.base 5 (.d8 0xc8)) 8 [7] (by
    intro r k root o h rd
    have b := rd.busData
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x2060ef
      (mov_r64_m64_effect_step_data 0x2060eb 0x48 (by decide) 7 (.base 5 (.d8 0xc8)) (by decide) rfl rfl)
      (mov_r64_m64_effect_exact_data 0x2060eb 0x48 (by decide) 7 (.base 5 (.d8 0xc8)) (by decide) rfl rfl)
      ⟨h.pc,b.limit,b⟩ b2060eb rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.reg 7,.rip] : List Component); simp; simpa using ne) rfl))

def op2060ef : Op .validate :=
  straight 0x2060ef 0x2060f1 [2] (by
    intro r k root o h
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x2060f1
      (mov_r32_r32_effect_step 0x2060ef 0xfa rfl)
      (mov_r32_r32_effect_exact 0x2060ef 0xfa rfl)
      h.pc b2060ef rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.reg 2,.rip] : List Component); simp; simpa using ne) rfl))

def op2060f1 : Op .validate :=
  straight 0x2060f1 0x2060f7 [8] (by
    intro r k root o h
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x2060f7
      (mov_r32_imm32_rex_effect_step 0x2060f1 0x41 0xb8 (by decide) (by unfold MovImmOpcode; decide) 0x1)
      (mov_r32_imm32_rex_effect_exact 0x2060f1 0x41 0xb8 (by decide) (by unfold MovImmOpcode; decide) 0x1)
      h.pc b2060f1 rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.reg 8,.rip] : List Component); simp; simpa using ne) rfl))

def op2060f7 : Op .validate :=
  straight 0x2060f7 0x2060fb [2] (by
    intro r k root o h
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x2060fb
      (cmov_r32_r32_rex_effect_step 0x2060f7 2 0x41 (by decide) 0xd0 rfl (cc (stage r k) 2))
      (cmov_r32_r32_rex_effect_exact 0x2060f7 2 0x41 (by decide) 0xd0 rfl (cc (stage r k) 2))
      ⟨h.pc,rfl⟩ b2060f7 rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.reg 2,.rip] : List Component); simp; simpa using ne) rfl))

def op2060fb : Op .validate :=
  straight 0x2060fb 0x2060fe [] (by
    intro r k root o h
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x2060fe
      (cmp_r64_r64_effect_step 0x2060fb 0x48 0xc6 (by decide) rfl)
      (cmp_r64_r64_effect_exact 0x2060fb 0x48 0xc6 (by decide) rfl)
      h.pc b2060fb rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.flags,.rip] : List Component); simp) rfl))

def op2060fe : Op .validate :=
  straight 0x2060fe 0x206101 [7] (by
    intro r k root o h
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x206101
      (cmov_r32_r32_effect_step 0x2060fe 3 0xfa rfl (cc (stage r k) 3))
      (cmov_r32_r32_effect_exact 0x2060fe 3 0xfa rfl (cc (stage r k) 3))
      ⟨h.pc,rfl⟩ b2060fe rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.reg 7,.rip] : List Component); simp; simpa using ne) rfl))

def op206101 : Op .validate :=
  writing 0x206101 0x206105 (.base 5 (.d8 0xc8)) 8 frame (by
    intro c r k gd y hy
    exact frameRange gd 56 8 (by decide) (by decide) y (by
      change area (R r k 5 + (0xc8#8).signExtend 64) 8 y at hy
      rw [BitVec.sub_eq_add_neg]
      exact hy)) (by
    intro r k root o h wr hi
    obtain ⟨d,_,_,_,regs,f⟩ := Trap.store64Step o h 0x48 (by decide) (.base 5 (.d8 0xc8)) (by decide) rfl rfl 7 b206101 rfl wr hi
    exact ⟨d,f,regs⟩)

def op206105 : Op .validate :=
  reading 0x206105 0x206109 (.base 5 (.d8 0xc0)) 8 [0] (by
    intro r k root o h rd
    have b := rd.busData
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x206109
      (mov_r64_m64_effect_step_data 0x206105 0x48 (by decide) 0 (.base 5 (.d8 0xc0)) (by decide) rfl rfl)
      (mov_r64_m64_effect_exact_data 0x206105 0x48 (by decide) 0 (.base 5 (.d8 0xc0)) (by decide) rfl rfl)
      ⟨h.pc,b.limit,b⟩ b206105 rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.reg 0,.rip] : List Component); simp; simpa using ne) rfl))

def op206109 : Op .validate :=
  straight 0x206109 0x20610c [] (by
    intro r k root o h
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x20610c
      (cmp_r64_r64_effect_step 0x206109 0x48 0xc1 (by decide) rfl)
      (cmp_r64_r64_effect_exact 0x206109 0x48 0xc1 (by decide) rfl)
      h.pc b206109 rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.flags,.rip] : List Component); simp) rfl))

def op20610c : Op .validate :=
  straight 0x20610c 0x206110 [0] (by
    intro r k root o h
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x206110
      (cmov_r64_r64_effect_step 0x20610c 7 0x48 (by decide) 0xc1 rfl (cc (stage r k) 7))
      (cmov_r64_r64_effect_exact 0x20610c 7 0x48 (by decide) 0xc1 rfl (cc (stage r k) 7))
      ⟨h.pc,rfl⟩ b20610c rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.reg 0,.rip] : List Component); simp; simpa using ne) rfl))

def op206110 : Op .validate :=
  writing 0x206110 0x206114 (.base 5 (.d8 0xc0)) 8 frame (by
    intro c r k gd y hy
    exact frameRange gd 64 8 (by decide) (by decide) y (by
      change area (R r k 5 + (0xc0#8).signExtend 64) 8 y at hy
      rw [BitVec.sub_eq_add_neg]
      exact hy)) (by
    intro r k root o h wr hi
    obtain ⟨d,_,_,_,regs,f⟩ := Trap.store64Step o h 0x48 (by decide) (.base 5 (.d8 0xc0)) (by decide) rfl rfl 0 b206110 rfl wr hi
    exact ⟨d,f,regs⟩)

def op206114 : Op .validate :=
  writing 0x206114 0x206117 (.base 5 (.d8 0xd0)) 4 frame (by
    intro c r k gd y hy
    exact frameRange gd 48 4 (by decide) (by decide) y (by
      change area (R r k 5 + (0xd0#8).signExtend 64) 4 y at hy
      rw [BitVec.sub_eq_add_neg]
      exact hy)) (by
    intro r k root o h wr hi
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    let addr := (show AddrMode from (.base 5 (.d8 0xd0))).addr (stage r k) 0x206117
    have w : Writable (stage r k).external.ram addr 4 := by rw [stage_ram]; exact wr
    obtain ⟨_,st⟩ := store h 0x206117 (memLoad (stage r k).external addr 32 + 1) w
      (inc_m32_effect_step_data 0x206114 (.base 5 (.d8 0xd0)) (by decide) rfl rfl)
      (inc_m32_effect_exact_data 0x206114 (.base 5 (.d8 0xd0)) (by decide) rfl rfl)
      ⟨h.pc,w.valid root,w.toBacked⟩ b206114 (Lift.applyWrites_mem_external _ _ _) rfl
      (by intro j; change _ ∉ [Component.mem _ _,.flags,.rip]; simp)
    exact rangeStore o h.covered st hi)

def op206117 : Op .validate :=
  straight 0x206117 0x206119 [1] (by
    intro r k root o h
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x206119
      (xor_r32_r32_effect_step 0x206117 0xc9 rfl)
      (xor_r32_r32_effect_exact 0x206117 0xc9 rfl)
      h.pc b206117 rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.reg 1,.flags,.rip] : List Component); simp; simpa using ne) rfl))

def op206119 : Op .validate :=
  straight 0x206119 0x20611c [0] (by
    intro r k root o h
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x20611c
      (mov_r64_r64_effect_step 0x206119 0x4c 0xe8 (by decide) rfl)
      (mov_r64_r64_effect_exact 0x206119 0x4c 0xe8 (by decide) rfl)
      h.pc b206119 rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.reg 0,.rip] : List Component); simp; simpa using ne) rfl))

def op20611c : Op .validate :=
  reading 0x20611c 0x206120 (.base 5 (.d8 0xd7)) 1 [7] (by
    intro r k root o h rd
    have b := rd.busData
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x206120
      (movzx_r32_m8_effect_step_data 0x20611c 7 (.base 5 (.d8 0xd7)) (by decide) rfl rfl)
      (movzx_r32_m8_effect_exact_data 0x20611c 7 (.base 5 (.d8 0xd7)) (by decide) rfl rfl)
      ⟨h.pc,b.limit,b⟩ b20611c rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.reg 7,.rip] : List Component); simp; simpa using ne) rfl))

def op206120 : Op .validate :=
  reading 0x206120 0x206124 (.base 5 (.d8 0xa8)) 8 [6] (by
    intro r k root o h rd
    have b := rd.busData
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x206124
      (mov_r64_m64_effect_step_data 0x206120 0x48 (by decide) 6 (.base 5 (.d8 0xa8)) (by decide) rfl rfl)
      (mov_r64_m64_effect_exact_data 0x206120 0x48 (by decide) 6 (.base 5 (.d8 0xa8)) (by decide) rfl rfl)
      ⟨h.pc,b.limit,b⟩ b206120 rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.reg 6,.rip] : List Component); simp; simpa using ne) rfl))

def op206124 : Op .validate :=
  reading 0x206124 0x206128 (.base 5 (.d8 0xb0)) 8 [8] (by
    intro r k root o h rd
    have b := rd.busData
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x206128
      (mov_r64_m64_effect_step_data 0x206124 0x4c (by decide) 0 (.base 5 (.d8 0xb0)) (by decide) rfl rfl)
      (mov_r64_m64_effect_exact_data 0x206124 0x4c (by decide) 0 (.base 5 (.d8 0xb0)) (by decide) rfl rfl)
      ⟨h.pc,b.limit,b⟩ b206124 rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.reg 8,.rip] : List Component); simp; simpa using ne) rfl))

def op206128 : Op .validate :=
  reading 0x206128 0x20612c (.base 5 (.d8 0x90)) 8 [15] (by
    intro r k root o h rd
    have b := rd.busData
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x20612c
      (mov_r64_m64_effect_step_data 0x206128 0x4c (by decide) 7 (.base 5 (.d8 0x90)) (by decide) rfl rfl)
      (mov_r64_m64_effect_exact_data 0x206128 0x4c (by decide) 7 (.base 5 (.d8 0x90)) (by decide) rfl rfl)
      ⟨h.pc,b.limit,b⟩ b206128 rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.reg 15,.rip] : List Component); simp; simpa using ne) rfl))

def op20612c : Op .validate :=
  straight 0x20612c 0x20612f [] (by
    intro r k root o h
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x20612f
      (test_r8_imm8_low_effect_step 0x20612c 0xc1 0x3 rfl rfl (by decide))
      (test_r8_imm8_low_effect_exact 0x20612c 0xc1 0x3 rfl rfl (by decide))
      h.pc b20612c rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.flags,.rip] : List Component); simp) rfl))

def op20612f : Op .validate :=
  ⟨0x20612f,fun r k => if cc (stage r k) 5 then 0x206150 else 0x206131,fun _ _ _ => True,[],by
    intro c r k root o h _
    have v := cond8 o h 5 0x1f _ rfl b20612f (by decide)
    exact ⟨v.dest,trailStill v.still,fun j _ => v.regs j⟩⟩

def op206131 : Op .validate :=
  straight 0x206131 0x206134 [] (by
    intro r k root o h
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x206134
      (cmp_r64_r64_effect_step 0x206131 0x49 0xf6 (by decide) rfl)
      (cmp_r64_r64_effect_exact 0x206131 0x49 0xf6 (by decide) rfl)
      h.pc b206131 rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.flags,.rip] : List Component); simp) rfl))

def op206134 : Op .validate :=
  straight 0x206134 0x206138 [7] (by
    intro r k root o h
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x206138
      (setcc_r8_rex_effect_step 0x206134 2 0x40 (by decide) 0xc7 rfl (cc (stage r k) 2))
      (setcc_r8_rex_effect_exact 0x206134 2 0x40 (by decide) 0xc7 rfl (cc (stage r k) 2))
      ⟨h.pc,rfl⟩ b206134 rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.reg 7,.rip] : List Component); simp; simpa using ne) rfl))

def op206138 : Op .validate :=
  straight 0x206138 0x20613c [12] (by
    intro r k root o h
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x20613c
      (add_r64_imm8_effect_step 0x206138 0x49 0xc4 0x38 (by decide) rfl rfl)
      (add_r64_imm8_effect_exact 0x206138 0x49 0xc4 0x38 (by decide) rfl rfl)
      h.pc b206138 rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.reg 12,.flags,.rip] : List Component); simp; simpa using ne) rfl))

def op20613c : Op .validate :=
  straight 0x20613c 0x206140 [1] (by
    intro r k root o h
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x206140
      (lea_r64_effect_step 0x20613c 0x4b (by decide) 1 (.sib 8 (some 14) 0 .none) (by decide) rfl rfl)
      (lea_r64_effect_exact 0x20613c 0x4b (by decide) 1 (.sib 8 (some 14) 0 .none) (by decide) rfl rfl)
      h.pc b20613c rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.reg 1,.rip] : List Component); simp; simpa using ne) rfl))

def op206140 : Op .validate :=
  straight 0x206140 0x206143 [1] (by
    intro r k root o h
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x206143
      (inc_r64_effect_step 0x206140 0x48 0xc1 (by decide) rfl rfl)
      (inc_r64_effect_exact 0x206140 0x48 0xc1 (by decide) rfl rfl)
      h.pc b206140 rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.reg 1,.flags,.rip] : List Component); simp; simpa using ne) rfl))

def op206143 : Op .validate :=
  straight 0x206143 0x206146 [14] (by
    intro r k root o h
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x206146
      (inc_r64_effect_step 0x206143 0x49 0xc6 (by decide) rfl rfl)
      (inc_r64_effect_exact 0x206143 0x49 0xc6 (by decide) rfl rfl)
      h.pc b206143 rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.reg 14,.flags,.rip] : List Component); simp; simpa using ne) rfl))

def op206146 : Op .validate :=
  straight 0x206146 0x20614a [] (by
    intro r k root o h
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x20614a
      (cmp_r64_imm8_effect_step 0x206146 0x48 0xf9 0x1 (by decide) rfl rfl)
      (cmp_r64_imm8_effect_exact 0x206146 0x48 0xf9 0x1 (by decide) rfl rfl)
      h.pc b206146 rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.flags,.rip] : List Component); simp) rfl))

def op20614a : Op .validate :=
  ⟨0x20614a,fun r k => if cc (stage r k) 5 then 0x20608e else 0x206150,fun _ _ _ => True,[],by
    intro c r k root o h _
    have v := cond32 o h 5 0xffffff3e _ rfl b20614a (by decide)
    exact ⟨v.dest,trailStill v.still,fun j _ => v.regs j⟩⟩

def op206150 : Op .validate :=
  reading 0x206150 0x206154 (.base 5 (.d8 0xd0)) 4 [] (by
    intro r k root o h rd
    have b := rd.busData
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x206154
      (cmp_m32_imm8_effect_step_data 0x206150 (.base 5 (.d8 0xd0)) (by decide) rfl rfl 0x0)
      (cmp_m32_imm8_effect_exact_data 0x206150 (.base 5 (.d8 0xd0)) (by decide) rfl rfl 0x0)
      ⟨h.pc,b.limit,b⟩ b206150 rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.flags,.rip] : List Component); simp) rfl))

def op206154 : Op .validate :=
  straight 0x206154 0x206157 [1] (by
    intro r k root o h
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x206157
      (setcc_r8_effect_step 0x206154 4 0xc1 rfl (by decide) (cc (stage r k) 4))
      (setcc_r8_effect_exact 0x206154 4 0xc1 rfl (by decide) (cc (stage r k) 4))
      ⟨h.pc,rfl⟩ b206154 rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.reg 1,.rip] : List Component); simp; simpa using ne) rfl))

def op206157 : Op .validate :=
  reading 0x206157 0x20615b (.base 5 (.d8 0xc8)) 4 [] (by
    intro r k root o h rd
    have b := rd.busData
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x20615b
      (cmp_m32_imm8_effect_step_data 0x206157 (.base 5 (.d8 0xc8)) (by decide) rfl rfl 0x0)
      (cmp_m32_imm8_effect_exact_data 0x206157 (.base 5 (.d8 0xc8)) (by decide) rfl rfl 0x0)
      ⟨h.pc,b.limit,b⟩ b206157 rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.flags,.rip] : List Component); simp) rfl))

def op20615b : Op .validate :=
  straight 0x20615b 0x20615e [2] (by
    intro r k root o h
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x20615e
      (setcc_r8_effect_step 0x20615b 4 0xc2 rfl (by decide) (cc (stage r k) 4))
      (setcc_r8_effect_exact 0x20615b 4 0xc2 rfl (by decide) (cc (stage r k) 4))
      ⟨h.pc,rfl⟩ b20615b rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.reg 2,.rip] : List Component); simp; simpa using ne) rfl))

def op20615e : Op .validate :=
  reading 0x20615e 0x206162 (.base 5 (.d8 0xc0)) 8 [6] (by
    intro r k root o h rd
    have b := rd.busData
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x206162
      (mov_r64_m64_effect_step_data 0x20615e 0x48 (by decide) 6 (.base 5 (.d8 0xc0)) (by decide) rfl rfl)
      (mov_r64_m64_effect_exact_data 0x20615e 0x48 (by decide) 6 (.base 5 (.d8 0xc0)) (by decide) rfl rfl)
      ⟨h.pc,b.limit,b⟩ b20615e rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.reg 6,.rip] : List Component); simp; simpa using ne) rfl))

def op206162 : Op .validate :=
  straight 0x206162 0x206169 [6] (by
    intro r k root o h
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x206169
      (add_r64_imm32_effect_step 0x206162 0x48 0xc6 0xfff (by decide) rfl rfl)
      (add_r64_imm32_effect_exact 0x206162 0x48 0xc6 0xfff (by decide) rfl rfl)
      h.pc b206162 rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.reg 6,.flags,.rip] : List Component); simp; simpa using ne) rfl))

def op206169 : Op .validate :=
  straight 0x206169 0x206170 [6] (by
    intro r k root o h
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x206170
      (and_r64_imm32_effect_step 0x206169 0x48 0xe6 0xfffff000 (by decide) rfl rfl)
      (and_r64_imm32_effect_exact 0x206169 0x48 0xe6 0xfffff000 (by decide) rfl rfl)
      h.pc b206169 rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.reg 6,.flags,.rip] : List Component); simp; simpa using ne) rfl))

def op206170 : Op .validate :=
  straight 0x206170 0x206173 [1] (by
    intro r k root o h
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x206173
      (or_r8_r8_rex_effect_step 0x206170 0x40 0xf9 (by decide) rfl)
      (or_r8_r8_rex_effect_exact 0x206170 0x40 0xf9 (by decide) rfl)
      h.pc b206170 rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.reg 1,.flags,.rip] : List Component); simp; simpa using ne) rfl))

def op206173 : Op .validate :=
  straight 0x206173 0x206175 [1] (by
    intro r k root o h
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x206175
      (or_r8_r8_effect_step 0x206173 0xd1 rfl (by decide) (by decide))
      (or_r8_r8_effect_exact 0x206173 0xd1 rfl (by decide) (by decide))
      h.pc b206173 rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.reg 1,.flags,.rip] : List Component); simp; simpa using ne) rfl))

def op206175 : Op .validate :=
  reading 0x206175 0x206179 (.base 5 (.d8 0x98)) 8 [14] (by
    intro r k root o h rd
    have b := rd.busData
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x206179
      (mov_r64_m64_effect_step_data 0x206175 0x4c (by decide) 6 (.base 5 (.d8 0x98)) (by decide) rfl rfl)
      (mov_r64_m64_effect_exact_data 0x206175 0x4c (by decide) 6 (.base 5 (.d8 0x98)) (by decide) rfl rfl)
      ⟨h.pc,b.limit,b⟩ b206175 rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.reg 14,.rip] : List Component); simp; simpa using ne) rfl))

def op206179 : Op .validate :=
  straight 0x206179 0x206182 [] (by
    intro r k root o h
    have v := jump8 o h 0x7 b206179 (by decide)
    exact ⟨v.toNext,fun j _ => v.regs j⟩)

def op20617b : Op .validate :=
  straight 0x20617b 0x20617d [1] (by
    intro r k root o h
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x20617d
      (mov_r8_imm8_effect_step 0x20617b 0xb1 (by decide) 0x1)
      (mov_r8_imm8_effect_exact 0x20617b 0xb1 (by decide) 0x1)
      h.pc b20617b rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.reg 1,.rip] : List Component); simp; simpa using ne) rfl))

def op20617d : Op .validate :=
  straight 0x20617d 0x20617f [6] (by
    intro r k root o h
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x20617f
      (xor_r32_r32_effect_step 0x20617d 0xf6 rfl)
      (xor_r32_r32_effect_exact 0x20617d 0xf6 rfl)
      h.pc b20617d rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.reg 6,.flags,.rip] : List Component); simp; simpa using ne) rfl))

def op20617f : Op .validate :=
  straight 0x20617f 0x206182 [0] (by
    intro r k root o h
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x206182
      (mov_r64_r64_effect_step 0x20617f 0x4c 0xe8 (by decide) rfl)
      (mov_r64_r64_effect_exact 0x20617f 0x4c 0xe8 (by decide) rfl)
      h.pc b20617f rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.reg 0,.rip] : List Component); simp; simpa using ne) rfl))

def op206182 : Op .validate :=
  straight 0x206182 0x206185 [] (by
    intro r k root o h
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x206185
      (test_r8_imm8_low_effect_step 0x206182 0xc1 0x1 rfl rfl (by decide))
      (test_r8_imm8_low_effect_exact 0x206182 0xc1 0x1 rfl rfl (by decide))
      h.pc b206182 rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.flags,.rip] : List Component); simp) rfl))

def op206185 : Op .validate :=
  ⟨0x206185,fun r k => if cc (stage r k) 5 then 0x206198 else 0x206187,fun _ _ _ => True,[],by
    intro c r k root o h _
    have v := cond8 o h 5 0x11 _ rfl b206185 (by decide)
    exact ⟨v.dest,trailStill v.still,fun j _ => v.regs j⟩⟩

def op206187 : Op .validate :=
  reading 0x206187 0x20618b (.base 5 (.d8 0xb8)) 8 [1] (by
    intro r k root o h rd
    have b := rd.busData
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x20618b
      (mov_r64_m64_effect_step_data 0x206187 0x48 (by decide) 1 (.base 5 (.d8 0xb8)) (by decide) rfl rfl)
      (mov_r64_m64_effect_exact_data 0x206187 0x48 (by decide) 1 (.base 5 (.d8 0xb8)) (by decide) rfl rfl)
      ⟨h.pc,b.limit,b⟩ b206187 rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.reg 1,.rip] : List Component); simp; simpa using ne) rfl))

def op20618b : Op .validate :=
  writing 0x20618b 0x20618e (.base 0 .none) 8 (fun c r k => R r k 0 = c.info ∧ c.info.toNat+20 ≤ 0x1600000) (by
    intro c r k gd y hy
    change area (R r k 0 + BitVec.ofNat 64 0) 8 y at hy
    rw [gd.1] at hy
    have := gd.2
    right; right
    unfold area at *
    rw [small_add (by omega)] at hy
    omega) (by
    intro r k root o h wr hi
    obtain ⟨d,_,_,_,regs,f⟩ := Trap.store64Step o h 0x48 (by decide) (.base 0 .none) (by decide) rfl rfl 1 b20618b rfl wr hi
    exact ⟨d,f,regs⟩)

def op20618e : Op .validate :=
  writing 0x20618e 0x206192 (.base 0 (.d8 0x8)) 8 (fun c r k => R r k 0 = c.info ∧ c.info.toNat+20 ≤ 0x1600000) (by
    intro c r k gd y hy
    change area (R r k 0 + BitVec.ofNat 64 8) 8 y at hy
    rw [gd.1] at hy
    have := gd.2
    right; right
    unfold area at *
    rw [small_add (by omega)] at hy
    omega) (by
    intro r k root o h wr hi
    obtain ⟨d,_,_,_,regs,f⟩ := Trap.store64Step o h 0x48 (by decide) (.base 0 (.d8 0x8)) (by decide) rfl rfl 6 b20618e rfl wr hi
    exact ⟨d,f,regs⟩)

def op206192 : Op .validate :=
  writing 0x206192 0x206196 (.base 0 (.d8 0x10)) 4 (fun c r k => R r k 0 = c.info ∧ c.info.toNat+20 ≤ 0x1600000) (by
    intro c r k gd y hy
    change area (R r k 0 + BitVec.ofNat 64 16) 4 y at hy
    rw [gd.1] at hy
    have := gd.2
    right; right
    unfold area at *
    rw [small_add (by omega)] at hy
    omega) (by
    intro r k root o h wr hi
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    let addr := (show AddrMode from (.base 0 (.d8 0x10))).addr (stage r k) 0x206196
    have w : Writable (stage r k).external.ram addr 4 := by rw [stage_ram]; exact wr
    obtain ⟨_,st⟩ := store h 0x206196 ((R r k 14).setWidth 32) w
      (mov_m32_r32_effect_step_data 0x206192 0x44 (by decide) 6 (.base 0 (.d8 0x10)) (by decide) rfl rfl)
      (mov_m32_r32_effect_exact_data 0x206192 0x44 (by decide) 6 (.base 0 (.d8 0x10)) (by decide) rfl rfl)
      ⟨h.pc,w.valid root⟩ b206192 (Lift.applyWrites_mem_external _ _ _) rfl
      (by intro j; change _ ∉ [Component.mem _ _,.rip]; simp)
    exact rangeStore o h.covered st hi)

def op206241 : Op .validate :=
  straight 0x206241 0x206244 [5] (by
    intro r k root o h
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x206244
      (mov_r64_r64_effect_step 0x206241 0x48 0xe5 (by decide) rfl)
      (mov_r64_r64_effect_exact 0x206241 0x48 0xe5 (by decide) rfl)
      h.pc b206241 rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.reg 5,.rip] : List Component); simp; simpa using ne) rfl))

def op206244 : Op .validate :=
  reading 0x206244 0x206247 (.base 7 .none) 8 [0] (by
    intro r k root o h rd
    have b := rd.busData
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x206247
      (mov_r64_m64_effect_step_data 0x206244 0x48 (by decide) 0 (.base 7 .none) (by decide) rfl rfl)
      (mov_r64_m64_effect_exact_data 0x206244 0x48 (by decide) 0 (.base 7 .none) (by decide) rfl rfl)
      ⟨h.pc,b.limit,b⟩ b206244 rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.reg 0,.rip] : List Component); simp; simpa using ne) rfl))

def op206251 : Op .validate :=
  straight 0x206251 0x206254 [5] (by
    intro r k root o h
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x206254
      (mov_r64_r64_effect_step 0x206251 0x48 0xe5 (by decide) rfl)
      (mov_r64_r64_effect_exact 0x206251 0x48 0xe5 (by decide) rfl)
      h.pc b206251 rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.reg 5,.rip] : List Component); simp; simpa using ne) rfl))

def op206254 : Op .validate :=
  reading 0x206254 0x206258 (.base 7 (.d8 0x20)) 8 [8] (by
    intro r k root o h rd
    have b := rd.busData
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x206258
      (mov_r64_m64_effect_step_data 0x206254 0x4c (by decide) 0 (.base 7 (.d8 0x20)) (by decide) rfl rfl)
      (mov_r64_m64_effect_exact_data 0x206254 0x4c (by decide) 0 (.base 7 (.d8 0x20)) (by decide) rfl rfl)
      ⟨h.pc,b.limit,b⟩ b206254 rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.reg 8,.rip] : List Component); simp; simpa using ne) rfl))

def op206258 : Op .validate :=
  reading 0x206258 0x20625c (.base 7 (.d8 0x28)) 8 [1] (by
    intro r k root o h rd
    have b := rd.busData
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x20625c
      (mov_r64_m64_effect_step_data 0x206258 0x48 (by decide) 1 (.base 7 (.d8 0x28)) (by decide) rfl rfl)
      (mov_r64_m64_effect_exact_data 0x206258 0x48 (by decide) 1 (.base 7 (.d8 0x28)) (by decide) rfl rfl)
      ⟨h.pc,b.limit,b⟩ b206258 rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.reg 1,.rip] : List Component); simp; simpa using ne) rfl))

def op20625c : Op .validate :=
  straight 0x20625c 0x206263 [0] (by
    intro r k root o h
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x206263
      (mov_r64_imm32_effect_step 0x20625c 0x48 0xc0 (by decide) rfl rfl 0xfffffff8)
      (mov_r64_imm32_effect_exact 0x20625c 0x48 0xc0 (by decide) rfl rfl 0xfffffff8)
      h.pc b20625c rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.reg 0,.rip] : List Component); simp; simpa using ne) rfl))

def op206263 : Op .validate :=
  straight 0x206263 0x206266 [] (by
    intro r k root o h
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x206266
      (cmp_r64_r64_effect_step 0x206263 0x49 0xc8 (by decide) rfl)
      (cmp_r64_r64_effect_exact 0x206263 0x49 0xc8 (by decide) rfl)
      h.pc b206263 rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.flags,.rip] : List Component); simp) rfl))

def op206266 : Op .validate :=
  ⟨0x206266,fun r k => if cc (stage r k) 7 then 0x2062ac else 0x206268,fun _ _ _ => True,[],by
    intro c r k root o h _
    have v := cond8 o h 7 0x44 _ rfl b206266 (by decide)
    exact ⟨v.dest,trailStill v.still,fun j _ => v.regs j⟩⟩

def op206268 : Op .validate :=
  straight 0x206268 0x20626b [] (by
    intro r k root o h
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x20626b
      (test_r64_r64_effect_step 0x206268 0x48 0xc9 (by decide) rfl)
      (test_r64_r64_effect_exact 0x206268 0x48 0xc9 (by decide) rfl)
      h.pc b206268 rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.flags,.rip] : List Component); simp) rfl))

def op20626b : Op .validate :=
  ⟨0x20626b,fun r k => if cc (stage r k) 4 then 0x2062ac else 0x20626d,fun _ _ _ => True,[],by
    intro c r k root o h _
    have v := cond8 o h 4 0x3f _ rfl b20626b (by decide)
    exact ⟨v.dest,trailStill v.still,fun j _ => v.regs j⟩⟩

def op20626d : Op .validate :=
  reading 0x20626d 0x206271 (.base 7 (.d8 0x8)) 8 [6] (by
    intro r k root o h rd
    have b := rd.busData
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x206271
      (sub_r64_m64_effect_step_data 0x20626d 0x48 (by decide) 6 (.base 7 (.d8 0x8)) (by decide) rfl rfl)
      (sub_r64_m64_effect_exact_data 0x20626d 0x48 (by decide) 6 (.base 7 (.d8 0x8)) (by decide) rfl rfl)
      ⟨h.pc,b.limit,b⟩ b20626d rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.reg 6,.flags,.rip] : List Component); simp; simpa using ne) rfl))

def op206271 : Op .validate :=
  ⟨0x206271,fun r k => if cc (stage r k) 2 then 0x2062ac else 0x206273,fun _ _ _ => True,[],by
    intro c r k root o h _
    have v := cond8 o h 2 0x39 _ rfl b206271 (by decide)
    exact ⟨v.dest,trailStill v.still,fun j _ => v.regs j⟩⟩

def op206273 : Op .validate :=
  straight 0x206273 0x206276 [] (by
    intro r k root o h
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x206276
      (cmp_r64_r64_effect_step 0x206273 0x49 0xf0 (by decide) rfl)
      (cmp_r64_r64_effect_exact 0x206273 0x49 0xf0 (by decide) rfl)
      h.pc b206273 rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.flags,.rip] : List Component); simp) rfl))

def op206276 : Op .validate :=
  ⟨0x206276,fun r k => if cc (stage r k) 7 then 0x2062ac else 0x206278,fun _ _ _ => True,[],by
    intro c r k root o h _
    have v := cond8 o h 7 0x34 _ rfl b206276 (by decide)
    exact ⟨v.dest,trailStill v.still,fun j _ => v.regs j⟩⟩

def op206278 : Op .validate :=
  reading 0x206278 0x20627c (.base 7 (.d8 0x10)) 8 [6] (by
    intro r k root o h rd
    have b := rd.busData
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x20627c
      (mov_r64_m64_effect_step_data 0x206278 0x48 (by decide) 6 (.base 7 (.d8 0x10)) (by decide) rfl rfl)
      (mov_r64_m64_effect_exact_data 0x206278 0x48 (by decide) 6 (.base 7 (.d8 0x10)) (by decide) rfl rfl)
      ⟨h.pc,b.limit,b⟩ b206278 rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.reg 6,.rip] : List Component); simp; simpa using ne) rfl))

def op20627c : Op .validate :=
  straight 0x20627c 0x206286 [7] (by
    intro r k root o h
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x206286
      (mov_r64_imm64_effect_step 0x20627c 0x48 0xbf (by decide) (by unfold MovImmOpcode; decide) 0xfffffffefe000000)
      (mov_r64_imm64_effect_exact 0x20627c 0x48 0xbf (by decide) (by unfold MovImmOpcode; decide) 0xfffffffefe000000)
      h.pc b20627c rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.reg 7,.rip] : List Component); simp; simpa using ne) rfl))

def op206286 : Op .validate :=
  straight 0x206286 0x206289 [7] (by
    intro r k root o h
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x206289
      (add_r64_r64_effect_step 0x206286 0x48 0xf7 (by decide) rfl)
      (add_r64_r64_effect_exact 0x206286 0x48 0xf7 (by decide) rfl)
      h.pc b206286 rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.reg 7,.flags,.rip] : List Component); simp; simpa using ne) rfl))

def op206289 : Op .validate :=
  straight 0x206289 0x206290 [] (by
    intro r k root o h
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x206290
      (cmp_r64_imm32_effect_step 0x206289 0x48 0xff 0xfe000000 (by decide) rfl rfl)
      (cmp_r64_imm32_effect_exact 0x206289 0x48 0xff 0xfe000000 (by decide) rfl rfl)
      h.pc b206289 rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.flags,.rip] : List Component); simp) rfl))

def op206290 : Op .validate :=
  ⟨0x206290,fun r k => if cc (stage r k) 2 then 0x2062ac else 0x206292,fun _ _ _ => True,[],by
    intro c r k root o h _
    have v := cond8 o h 2 0x1a _ rfl b206290 (by decide)
    exact ⟨v.dest,trailStill v.still,fun j _ => v.regs j⟩⟩

def op206292 : Op .validate :=
  straight 0x206292 0x20629c [7] (by
    intro r k root o h
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x20629c
      (mov_r64_imm64_effect_step 0x206292 0x48 0xbf (by decide) (by unfold MovImmOpcode; decide) 0x102000000)
      (mov_r64_imm64_effect_exact 0x206292 0x48 0xbf (by decide) (by unfold MovImmOpcode; decide) 0x102000000)
      h.pc b206292 rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.reg 7,.rip] : List Component); simp; simpa using ne) rfl))

def op20629c : Op .validate :=
  straight 0x20629c 0x20629f [7] (by
    intro r k root o h
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x20629f
      (sub_r64_r64_effect_step 0x20629c 0x48 0xf7 (by decide) rfl)
      (sub_r64_r64_effect_exact 0x20629c 0x48 0xf7 (by decide) rfl)
      h.pc b20629c rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.reg 7,.flags,.rip] : List Component); simp; simpa using ne) rfl))

def op20629f : Op .validate :=
  straight 0x20629f 0x2062a2 [] (by
    intro r k root o h
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x2062a2
      (cmp_r64_r64_effect_step 0x20629f 0x48 0xf9 (by decide) rfl)
      (cmp_r64_r64_effect_exact 0x20629f 0x48 0xf9 (by decide) rfl)
      h.pc b20629f rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.flags,.rip] : List Component); simp) rfl))

def op2062a2 : Op .validate :=
  ⟨0x2062a2,fun r k => if cc (stage r k) 7 then 0x2062ac else 0x2062a4,fun _ _ _ => True,[],by
    intro c r k root o h _
    have v := cond8 o h 7 0x8 _ rfl b2062a2 (by decide)
    exact ⟨v.dest,trailStill v.still,fun j _ => v.regs j⟩⟩

def op2062a4 : Op .validate :=
  straight 0x2062a4 0x2062a7 [1] (by
    intro r k root o h
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x2062a7
      (add_r64_r64_effect_step 0x2062a4 0x48 0xf1 (by decide) rfl)
      (add_r64_r64_effect_exact 0x2062a4 0x48 0xf1 (by decide) rfl)
      h.pc b2062a4 rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.reg 1,.flags,.rip] : List Component); simp; simpa using ne) rfl))

def op2062aa : Op .validate :=
  straight 0x2062aa 0x2062ac [0] (by
    intro r k root o h
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x2062ac
      (xor_r32_r32_effect_step 0x2062aa 0xc0 rfl)
      (xor_r32_r32_effect_exact 0x2062aa 0xc0 rfl)
      h.pc b2062aa rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.reg 0,.flags,.rip] : List Component); simp; simpa using ne) rfl))

end JobChannel.HTTPS.Agent.Low.ElfExec
