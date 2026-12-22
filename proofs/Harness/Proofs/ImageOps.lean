import Harness.Proofs.ElfStep
import X86Proofs.Instructions.Add.Generated.Imm32.Triple
import X86Proofs.Instructions.Add.Generated.Imm8.Triple
import X86Proofs.Instructions.Add.Generated.RR.Triple
import X86Proofs.Instructions.And.Generated.Imm8.Triple
import X86Proofs.Instructions.Cmov.Generated.RR.Triple
import X86Proofs.Instructions.Cmp.Generated.RR.Triple
import X86Proofs.Instructions.Inc.Generated.R.Triple
import X86Proofs.Instructions.Lea.Generated.RM.Triple
import X86Proofs.Instructions.Lea.Triple
import X86Proofs.Instructions.Mov.Generated.RM.Triple
import X86Proofs.Instructions.Mov.Triple
import X86Proofs.Instructions.MovLoad.Triple
import X86Proofs.Instructions.MovStore.Triple
import X86Proofs.Instructions.NopMem.Triple
import X86Proofs.Instructions.Shl.Generated.R.Triple
import X86Proofs.Instructions.Sub.Generated.Imm8.Triple
import X86Proofs.Instructions.Sub.Generated.RR.Triple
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

def op2016ef : Op .commit :=
  straight 0x2016ef 0x2016f2 [7] (by
    intro r k root o h
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x2016f2
      (mov_r64_r64_effect_step 0x2016ef 0x48 0xdf (by decide) rfl)
      (mov_r64_r64_effect_exact 0x2016ef 0x48 0xdf (by decide) rfl)
      h.pc b2016ef rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.reg 7,.rip] : List Component); simp; simpa using ne) rfl))

def op2016f2 : Op .commit :=
  straight 0x2016f2 0x2016f5 [6] (by
    intro r k root o h
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x2016f5
      (mov_r64_r64_effect_step 0x2016f2 0x4c 0xfe (by decide) rfl)
      (mov_r64_r64_effect_exact 0x2016f2 0x4c 0xfe (by decide) rfl)
      h.pc b2016f2 rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.reg 6,.rip] : List Component); simp; simpa using ne) rfl))

def op2016f5 : Op .commit :=
  straight 0x2016f5 0x2016f8 [2] (by
    intro r k root o h
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x2016f8
      (mov_r64_r64_effect_step 0x2016f5 0x4c 0xf2 (by decide) rfl)
      (mov_r64_r64_effect_exact 0x2016f5 0x4c 0xf2 (by decide) rfl)
      h.pc b2016f5 rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.reg 2,.rip] : List Component); simp; simpa using ne) rfl))

def op2016f8 : Op .commit :=
  pushing 0x2016f8 0x2062b0 (fun _ _ => 0x2016fd) (fun o h v => call o h rfl v 0x4bb3 b2016f8 (by decide))

def op2016fd : Op .commit :=
  straight 0x2016fd 0x201700 [12] (by
    intro r k root o h
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x201700
      (mov_r64_r64_effect_step 0x2016fd 0x49 0xc4 (by decide) rfl)
      (mov_r64_r64_effect_exact 0x2016fd 0x49 0xc4 (by decide) rfl)
      h.pc b2016fd rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.reg 12,.rip] : List Component); simp; simpa using ne) rfl))

def op201700 : Op .commit :=
  straight 0x201700 0x201703 [] (by
    intro r k root o h
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x201703
      (test_r64_r64_effect_step 0x201700 0x48 0xc0 (by decide) rfl)
      (test_r64_r64_effect_exact 0x201700 0x48 0xc0 (by decide) rfl)
      h.pc b201700 rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.flags,.rip] : List Component); simp) rfl))

def op201703 : Op .commit :=
  ⟨0x201703,fun r k => if cc (stage r k) 5 then 0x20186f else 0x201709,fun _ _ _ => True,[],by
    intro c r k root o h _
    have v := cond32 o h 5 0x166 _ rfl b201703 (by decide)
    exact ⟨v.dest,trailStill v.still,fun j _ => v.regs j⟩⟩

def op201709 : Op .commit :=
  writing 0x201709 0x20170d (.base 5 (.d8 0xc8)) 8 frame (by
    intro c r k gd y hy
    exact frameRange gd 56 8 (by decide) (by decide) y (by
      change area (R r k 5 + (0xc8#8).signExtend 64) 8 y at hy
      rw [BitVec.sub_eq_add_neg]
      exact hy)) (by
    intro r k root o h wr hi
    obtain ⟨d,_,_,_,regs,f⟩ := Trap.store64Step o h 0x4c (by decide) (.base 5 (.d8 0xc8)) (by decide) rfl rfl 6 b201709 rfl wr hi
    exact ⟨d,f,regs⟩)

def op20170d : Op .commit :=
  straight 0x20170d 0x201717 [14] (by
    intro r k root o h
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x201717
      (mov_r64_imm64_effect_step 0x20170d 0x49 0xbe (by decide) (by unfold MovImmOpcode; decide) 0x103ef0000)
      (mov_r64_imm64_effect_exact 0x20170d 0x49 0xbe (by decide) (by unfold MovImmOpcode; decide) 0x103ef0000)
      h.pc b20170d rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.reg 14,.rip] : List Component); simp; simpa using ne) rfl))

def op201717 : Op .commit :=
  straight 0x201717 0x20171a [7] (by
    intro r k root o h
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x20171a
      (mov_r64_r64_effect_step 0x201717 0x48 0xdf (by decide) rfl)
      (mov_r64_r64_effect_exact 0x201717 0x48 0xdf (by decide) rfl)
      h.pc b201717 rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.reg 7,.rip] : List Component); simp; simpa using ne) rfl))

def op20171a : Op .commit :=
  straight 0x20171a 0x20171d [6] (by
    intro r k root o h
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x20171d
      (mov_r64_r64_effect_step 0x20171a 0x4c 0xf6 (by decide) rfl)
      (mov_r64_r64_effect_exact 0x20171a 0x4c 0xf6 (by decide) rfl)
      h.pc b20171a rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.reg 6,.rip] : List Component); simp; simpa using ne) rfl))

def op20171d : Op .commit :=
  pushing 0x20171d 0x2053e0 (fun _ _ => 0x201722) (fun o h v => call o h rfl v 0x3cbe b20171d (by decide))

def op201722 : Op .commit :=
  straight 0x201722 0x201729 [12] (by
    intro r k root o h
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x201729
      (mov_r64_imm32_effect_step 0x201722 0x49 0xc4 (by decide) rfl rfl 0xfffffff4)
      (mov_r64_imm32_effect_exact 0x201722 0x49 0xc4 (by decide) rfl rfl 0xfffffff4)
      h.pc b201722 rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.reg 12,.rip] : List Component); simp; simpa using ne) rfl))

def op201729 : Op .commit :=
  straight 0x201729 0x20172c [] (by
    intro r k root o h
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x20172c
      (test_r64_r64_effect_step 0x201729 0x48 0xc0 (by decide) rfl)
      (test_r64_r64_effect_exact 0x201729 0x48 0xc0 (by decide) rfl)
      h.pc b201729 rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.flags,.rip] : List Component); simp) rfl))

def op20172c : Op .commit :=
  ⟨0x20172c,fun r k => if cc (stage r k) 5 then 0x2017a7 else 0x20172e,fun _ _ _ => True,[],by
    intro c r k root o h _
    have v := cond8 o h 5 0x79 _ rfl b20172c (by decide)
    exact ⟨v.dest,trailStill v.still,fun j _ => v.regs j⟩⟩

def op20172e : Op .commit :=
  straight 0x20172e 0x201735 [13] (by
    intro r k root o h
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x201735
      (lea_r64_effect_step 0x20172e 0x4d (by decide) 5 (.base 14 (.d32 0x1000)) (by decide) rfl rfl)
      (lea_r64_effect_exact 0x20172e 0x4d (by decide) 5 (.base 14 (.d32 0x1000)) (by decide) rfl rfl)
      h.pc b20172e rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.reg 13,.rip] : List Component); simp; simpa using ne) rfl))

def op201735 : Op .commit :=
  writing 0x201735 0x201739 (.base 5 (.d8 0xd0)) 8 frame (by
    intro c r k gd y hy
    exact frameRange gd 48 8 (by decide) (by decide) y (by
      change area (R r k 5 + (0xd0#8).signExtend 64) 8 y at hy
      rw [BitVec.sub_eq_add_neg]
      exact hy)) (by
    intro r k root o h wr hi
    obtain ⟨d,_,_,_,regs,f⟩ := Trap.store64Step o h 0x4c (by decide) (.base 5 (.d8 0xd0)) (by decide) rfl rfl 6 b201735 rfl wr hi
    exact ⟨d,f,regs⟩)

def op201739 : Op .commit :=
  straight 0x201739 0x201740 [14] (by
    intro r k root o h
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x201740
      (add_r64_imm32_effect_step 0x201739 0x49 0xc6 0xfefff (by decide) rfl rfl)
      (add_r64_imm32_effect_exact 0x201739 0x49 0xc6 0xfefff (by decide) rfl rfl)
      h.pc b201739 rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.reg 14,.flags,.rip] : List Component); simp; simpa using ne) rfl))

def op201740 : Op .commit :=
  straight 0x201740 0x201747 [15] (by
    intro r k root o h
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x201747
      (lea_r64_effect_step 0x201740 0x4d (by decide) 7 (.base 13 (.d32 0xfffff000)) (by decide) rfl rfl)
      (lea_r64_effect_exact 0x201740 0x4d (by decide) 7 (.base 13 (.d32 0xfffff000)) (by decide) rfl rfl)
      h.pc b201740 rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.reg 15,.rip] : List Component); simp; simpa using ne) rfl))

def op201747 : Op .commit :=
  straight 0x201747 0x20174a [] (by
    intro r k root o h
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x20174a
      (cmp_r64_r64_effect_step 0x201747 0x4d 0xf7 (by decide) rfl)
      (cmp_r64_r64_effect_exact 0x201747 0x4d 0xf7 (by decide) rfl)
      h.pc b201747 rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.flags,.rip] : List Component); simp) rfl))

def op20174a : Op .commit :=
  ⟨0x20174a,fun r k => if cc (stage r k) 7 then 0x201768 else 0x20174c,fun _ _ _ => True,[],by
    intro c r k root o h _
    have v := cond8 o h 7 0x1c _ rfl b20174a (by decide)
    exact ⟨v.dest,trailStill v.still,fun j _ => v.regs j⟩⟩

def op20174c : Op .commit :=
  straight 0x20174c 0x20174f [7] (by
    intro r k root o h
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x20174f
      (mov_r64_r64_effect_step 0x20174c 0x48 0xdf (by decide) rfl)
      (mov_r64_r64_effect_exact 0x20174c 0x48 0xdf (by decide) rfl)
      h.pc b20174c rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.reg 7,.rip] : List Component); simp; simpa using ne) rfl))

def op20174f : Op .commit :=
  straight 0x20174f 0x201752 [6] (by
    intro r k root o h
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x201752
      (mov_r64_r64_effect_step 0x20174f 0x4c 0xee (by decide) rfl)
      (mov_r64_r64_effect_exact 0x20174f 0x4c 0xee (by decide) rfl)
      h.pc b20174f rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.reg 6,.rip] : List Component); simp; simpa using ne) rfl))

def op201752 : Op .commit :=
  pushing 0x201752 0x2053e0 (fun _ _ => 0x201757) (fun o h v => call o h rfl v 0x3c89 b201752 (by decide))

def op201757 : Op .commit :=
  straight 0x201757 0x20175e [13] (by
    intro r k root o h
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x20175e
      (add_r64_imm32_effect_step 0x201757 0x49 0xc5 0x1000 (by decide) rfl rfl)
      (add_r64_imm32_effect_exact 0x201757 0x49 0xc5 0x1000 (by decide) rfl rfl)
      h.pc b201757 rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.reg 13,.flags,.rip] : List Component); simp; simpa using ne) rfl))

def op20175e : Op .commit :=
  straight 0x20175e 0x201761 [] (by
    intro r k root o h
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x201761
      (test_r64_r64_effect_step 0x20175e 0x48 0xc0 (by decide) rfl)
      (test_r64_r64_effect_exact 0x20175e 0x48 0xc0 (by decide) rfl)
      h.pc b20175e rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.flags,.rip] : List Component); simp) rfl))

def op201761 : Op .commit :=
  ⟨0x201761,fun r k => if cc (stage r k) 4 then 0x201740 else 0x201763,fun _ _ _ => True,[],by
    intro c r k root o h _
    have v := cond8 o h 4 0xdd _ rfl b201761 (by decide)
    exact ⟨v.dest,trailStill v.still,fun j _ => v.regs j⟩⟩

def op201763 : Op .commit :=
  straight 0x201763 0x201766 [] (by
    intro r k root o h
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x201766
      (cmp_r64_r64_effect_step 0x201763 0x4d 0xf7 (by decide) rfl)
      (cmp_r64_r64_effect_exact 0x201763 0x4d 0xf7 (by decide) rfl)
      h.pc b201763 rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.flags,.rip] : List Component); simp) rfl))

def op201766 : Op .commit :=
  ⟨0x201766,fun r k => if cc (stage r k) 6 then 0x2017a7 else 0x201768,fun _ _ _ => True,[],by
    intro c r k root o h _
    have v := cond8 o h 6 0x3f _ rfl b201766 (by decide)
    exact ⟨v.dest,trailStill v.still,fun j _ => v.regs j⟩⟩

def op201768 : Op .commit :=
  reading 0x201768 0x20176f (.rip 0xf3a9) 8 [1] (by
    intro r k root o h rd
    have b := rd.busData
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x20176f
      (mov_r64_m64_effect_step_data 0x201768 0x48 (by decide) 1 (.rip 0xf3a9) (by decide) rfl rfl)
      (mov_r64_m64_effect_exact_data 0x201768 0x48 (by decide) 1 (.rip 0xf3a9) (by decide) rfl rfl)
      ⟨h.pc,b.limit,b⟩ b201768 rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.reg 1,.rip] : List Component); simp; simpa using ne) rfl))

def op20176f : Op .commit :=
  straight 0x20176f 0x201779 [14] (by
    intro r k root o h
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x201779
      (mov_r64_imm64_effect_step 0x20176f 0x49 0xbe (by decide) (by unfold MovImmOpcode; decide) 0x103ef0000)
      (mov_r64_imm64_effect_exact 0x20176f 0x49 0xbe (by decide) (by unfold MovImmOpcode; decide) 0x103ef0000)
      h.pc b20176f rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.reg 14,.rip] : List Component); simp; simpa using ne) rfl))

def op201779 : Op .commit :=
  straight 0x201779 0x20177c [14] (by
    intro r k root o h
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x20177c
      (sub_r64_r64_effect_step 0x201779 0x49 0xce (by decide) rfl)
      (sub_r64_r64_effect_exact 0x201779 0x49 0xce (by decide) rfl)
      h.pc b201779 rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.reg 14,.flags,.rip] : List Component); simp; simpa using ne) rfl))

def op20177c : Op .commit :=
  straight 0x20177c 0x201783 [14] (by
    intro r k root o h
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x201783
      (add_r64_imm32_effect_step 0x20177c 0x49 0xc6 0x100000 (by decide) rfl rfl)
      (add_r64_imm32_effect_exact 0x20177c 0x49 0xc6 0x100000 (by decide) rfl rfl)
      h.pc b20177c rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.reg 14,.flags,.rip] : List Component); simp; simpa using ne) rfl))

def op201783 : Op .commit :=
  straight 0x201783 0x201787 [14] (by
    intro r k root o h
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x201787
      (and_r64_imm8_effect_step 0x201783 0x49 0xe6 0xf0 (by decide) rfl rfl)
      (and_r64_imm8_effect_exact 0x201783 0x49 0xe6 0xf0 (by decide) rfl rfl)
      h.pc b201783 rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.reg 14,.flags,.rip] : List Component); simp; simpa using ne) rfl))

def op201787 : Op .commit :=
  straight 0x201787 0x20178c [2] (by
    intro r k root o h
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x20178c
      (mov_r32_imm32_effect_step 0x201787 0xba (by unfold MovImmOpcode; decide) 0x210b20)
      (mov_r32_imm32_effect_exact 0x201787 0xba (by unfold MovImmOpcode; decide) 0x210b20)
      h.pc b201787 rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.reg 2,.rip] : List Component); simp; simpa using ne) rfl))

def op20178c : Op .commit :=
  straight 0x20178c 0x20178f [7] (by
    intro r k root o h
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x20178f
      (mov_r64_r64_effect_step 0x20178c 0x48 0xdf (by decide) rfl)
      (mov_r64_r64_effect_exact 0x20178c 0x48 0xdf (by decide) rfl)
      h.pc b20178c rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.reg 7,.rip] : List Component); simp; simpa using ne) rfl))

def op20178f : Op .commit :=
  straight 0x20178f 0x201792 [6] (by
    intro r k root o h
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x201792
      (mov_r64_r64_effect_step 0x20178f 0x4c 0xf6 (by decide) rfl)
      (mov_r64_r64_effect_exact 0x20178f 0x4c 0xf6 (by decide) rfl)
      h.pc b20178f rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.reg 6,.rip] : List Component); simp; simpa using ne) rfl))

def op201792 : Op .commit :=
  pushing 0x201792 0x205b90 (fun _ _ => 0x201797) (fun o h v => call o h rfl v 0x43f9 b201792 (by decide))

def op201797 : Op .commit :=
  straight 0x201797 0x20179a [] (by
    intro r k root o h
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x20179a
      (test_r64_r64_effect_step 0x201797 0x48 0xc0 (by decide) rfl)
      (test_r64_r64_effect_exact 0x201797 0x48 0xc0 (by decide) rfl)
      h.pc b201797 rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.flags,.rip] : List Component); simp) rfl))

def op20179a : Op .commit :=
  ⟨0x20179a,fun r k => if cc (stage r k) 4 then 0x201881 else 0x2017a0,fun _ _ _ => True,[],by
    intro c r k root o h _
    have v := cond32 o h 4 0xe1 _ rfl b20179a (by decide)
    exact ⟨v.dest,trailStill v.still,fun j _ => v.regs j⟩⟩

def op2017a0 : Op .commit :=
  straight 0x2017a0 0x2017a7 [12] (by
    intro r k root o h
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x2017a7
      (mov_r64_imm32_effect_step 0x2017a0 0x49 0xc4 (by decide) rfl rfl 0xfffffff2)
      (mov_r64_imm32_effect_exact 0x2017a0 0x49 0xc4 (by decide) rfl rfl 0xfffffff2)
      h.pc b2017a0 rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.reg 12,.rip] : List Component); simp; simpa using ne) rfl))

def op2017a7 : Op .commit :=
  straight 0x2017a7 0x2017aa [] (by
    intro r k root o h
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x2017aa
      (test_r64_r64_effect_step 0x2017a7 0x4d 0xe4 (by decide) rfl)
      (test_r64_r64_effect_exact 0x2017a7 0x4d 0xe4 (by decide) rfl)
      h.pc b2017a7 rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.flags,.rip] : List Component); simp) rfl))

def op2017aa : Op .commit :=
  reading 0x2017aa 0x2017ae (.base 5 (.d8 0xc8)) 8 [15] (by
    intro r k root o h rd
    have b := rd.busData
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x2017ae
      (mov_r64_m64_effect_step_data 0x2017aa 0x4c (by decide) 7 (.base 5 (.d8 0xc8)) (by decide) rfl rfl)
      (mov_r64_m64_effect_exact_data 0x2017aa 0x4c (by decide) 7 (.base 5 (.d8 0xc8)) (by decide) rfl rfl)
      ⟨h.pc,b.limit,b⟩ b2017aa rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.reg 15,.rip] : List Component); simp; simpa using ne) rfl))

def op2017ae : Op .commit :=
  ⟨0x2017ae,fun r k => if cc (stage r k) 5 then 0x20186f else 0x2017b4,fun _ _ _ => True,[],by
    intro c r k root o h _
    have v := cond32 o h 5 0xbb _ rfl b2017ae (by decide)
    exact ⟨v.dest,trailStill v.still,fun j _ => v.regs j⟩⟩

def op20185a : Op .commit :=
  reading 0x20185a 0x20185e (.base 15 (.d8 0x8)) 8 [0] (by
    intro r k root o h rd
    have b := rd.busData
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x20185e
      (mov_r64_m64_effect_step_data 0x20185a 0x49 (by decide) 0 (.base 15 (.d8 0x8)) (by decide) rfl rfl)
      (mov_r64_m64_effect_exact_data 0x20185a 0x49 (by decide) 0 (.base 15 (.d8 0x8)) (by decide) rfl rfl)
      ⟨h.pc,b.limit,b⟩ b20185a rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.reg 0,.rip] : List Component); simp; simpa using ne) rfl))

def op20185e : Op .commit :=
  writing 0x20185e 0x201865 (.base 3 (.d32 0x2e8)) 8 (fun c r k => R r k 3 = Sched.proc c.who) (by
    intro c r k gd y hy
    change area (R r k 3 + BitVec.ofNat 64 744) 8 y at hy
    rw [gd] at hy
    have := Sched.procNat c.who
    right; right; left
    unfold area at hy
    rw [small_add (by omega)] at hy
    unfold procBytes
    omega) (by
    intro r k root o h wr hi
    obtain ⟨d,_,_,_,regs,f⟩ := Trap.store64Step o h 0x48 (by decide) (.base 3 (.d32 0x2e8)) (by decide) rfl rfl 0 b20185e rfl wr hi
    exact ⟨d,f,regs⟩)

def op201865 : Op .commit :=
  writing 0x201865 0x20186c (.base 3 (.d32 0x2f0)) 8 (fun c r k => R r k 3 = Sched.proc c.who) (by
    intro c r k gd y hy
    change area (R r k 3 + BitVec.ofNat 64 752) 8 y at hy
    rw [gd] at hy
    have := Sched.procNat c.who
    right; right; left
    unfold area at hy
    rw [small_add (by omega)] at hy
    unfold procBytes
    omega) (by
    intro r k root o h wr hi
    obtain ⟨d,_,_,_,regs,f⟩ := Trap.store64Step o h 0x48 (by decide) (.base 3 (.d32 0x2f0)) (by decide) rfl rfl 0 b201865 rfl wr hi
    exact ⟨d,f,regs⟩)

def op20186c : Op .commit :=
  straight 0x20186c 0x20186f [12] (by
    intro r k root o h
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x20186f
      (xor_r32_r32_rex_effect_step 0x20186c 0x45 0xe4 (by decide) rfl)
      (xor_r32_r32_rex_effect_exact 0x20186c 0x45 0xe4 (by decide) rfl)
      h.pc b20186c rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.reg 12,.flags,.rip] : List Component); simp; simpa using ne) rfl))

def op20186f : Op .commit :=
  straight 0x20186f 0x201872 [0] (by
    intro r k root o h
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x201872
      (mov_r64_r64_effect_step 0x20186f 0x4c 0xe0 (by decide) rfl)
      (mov_r64_r64_effect_exact 0x20186f 0x4c 0xe0 (by decide) rfl)
      h.pc b20186f rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.reg 0,.rip] : List Component); simp; simpa using ne) rfl))

def op201881 : Op .commit :=
  reading 0x201881 0x201887 (.rip 0xf289) 4 [0] (by
    intro r k root o h rd
    have b := rd.busData
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x201887
      (mov_r32_m32_low_effect_step_data 0x201881 0 (.rip 0xf289) (by decide) rfl rfl)
      (mov_r32_m32_low_effect_exact_data 0x201881 0 (.rip 0xf289) (by decide) rfl rfl)
      ⟨h.pc,b.limit,b⟩ b201881 rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.reg 0,.rip] : List Component); simp; simpa using ne) rfl))

def op201887 : Op .commit :=
  reading 0x201887 0x20188d (.rip 0xf287) 4 [2] (by
    intro r k root o h rd
    have b := rd.busData
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x20188d
      (mov_r32_m32_low_effect_step_data 0x201887 2 (.rip 0xf287) (by decide) rfl rfl)
      (mov_r32_m32_low_effect_exact_data 0x201887 2 (.rip 0xf287) (by decide) rfl rfl)
      ⟨h.pc,b.limit,b⟩ b201887 rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.reg 2,.rip] : List Component); simp; simpa using ne) rfl))

def op20188d : Op .commit :=
  straight 0x20188d 0x20188f [2] (by
    intro r k root o h
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x20188f
      (add_r32_r32_effect_step 0x20188d 0xc2 rfl)
      (add_r32_r32_effect_exact 0x20188d 0xc2 rfl)
      h.pc b20188d rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.reg 2,.flags,.rip] : List Component); simp; simpa using ne) rfl))

def op20188f : Op .commit :=
  writing 0x20188f 0x201896 (.rip 0x1038a) 8 (fun _ _ _ => True) (by
    intro c r k gd y hy
    change 0x211c20 ≤ y ∧ y < 0x211c20+8 at hy
    exact .inr (.inr (.inr (by omega)))) (by
    intro r k root o h wr hi
    obtain ⟨d,_,_,_,regs,f⟩ := Trap.store64Step o h 0x48 (by decide) (.rip 0x1038a) (by decide) rfl rfl 0 b20188f rfl wr hi
    exact ⟨d,f,regs⟩)

def op201896 : Op .commit :=
  straight 0x201896 0x201899 [] (by
    intro r k root o h
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x201899
      (test_r64_r64_effect_step 0x201896 0x48 0xc0 (by decide) rfl)
      (test_r64_r64_effect_exact 0x201896 0x48 0xc0 (by decide) rfl)
      h.pc b201896 rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.flags,.rip] : List Component); simp) rfl))

def op201899 : Op .commit :=
  ⟨0x201899,fun r k => if cc (stage r k) 4 then 0x2018cf else 0x20189b,fun _ _ _ => True,[],by
    intro c r k root o h _
    have v := cond8 o h 4 0x34 _ rfl b201899 (by decide)
    exact ⟨v.dest,trailStill v.still,fun j _ => v.regs j⟩⟩

def op20189b : Op .commit :=
  straight 0x20189b 0x2018a3 [1] (by
    intro r k root o h
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x2018a3
      (lea_r64_effect_step 0x20189b 0x48 (by decide) 1 (.abs (some 0) 3 0x0) (by decide) rfl rfl)
      (lea_r64_effect_exact 0x20189b 0x48 (by decide) 1 (.abs (some 0) 3 0x0) (by decide) rfl rfl)
      h.pc b20189b rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.reg 1,.rip] : List Component); simp; simpa using ne) rfl))

def op2018a3 : Op .commit :=
  straight 0x2018a3 0x2018a5 [6] (by
    intro r k root o h
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x2018a5
      (xor_r32_r32_effect_step 0x2018a3 0xf6 rfl)
      (xor_r32_r32_effect_exact 0x2018a3 0xf6 rfl)
      h.pc b2018a3 rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.reg 6,.flags,.rip] : List Component); simp; simpa using ne) rfl))

def op2018a5 : Op .commit :=
  straight 0x2018a5 0x2018b0 [] (by
    intro r k root o h
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x2018b0
      (nop_m_effect_step 0x2018a5 [0x66,0x66,0x2e] (by decide) (by decide) (.sib 0 (some 0) 0 (.d32 0x0)) (by decide) rfl rfl)
      (nop_m_effect_exact 0x2018a5 [0x66,0x66,0x2e] (by decide) (by decide) (.sib 0 (some 0) 0 (.d32 0x0)) (by decide) rfl rfl)
      h.pc b2018a5 rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.rip] : List Component); simp) rfl))

def op2018b0 : Op .commit :=
  reading 0x2018b0 0x2018b7 (.base 6 (.d32 0x211b20)) 8 [7] (by
    intro r k root o h rd
    have b := rd.busData
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x2018b7
      (mov_r64_m64_effect_step_data 0x2018b0 0x48 (by decide) 7 (.base 6 (.d32 0x211b20)) (by decide) rfl rfl)
      (mov_r64_m64_effect_exact_data 0x2018b0 0x48 (by decide) 7 (.base 6 (.d32 0x211b20)) (by decide) rfl rfl)
      ⟨h.pc,b.limit,b⟩ b2018b0 rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.reg 7,.rip] : List Component); simp; simpa using ne) rfl))

def op2018b7 : Op .commit :=
  straight 0x2018b7 0x2018ba [7] (by
    intro r k root o h
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x2018ba
      (add_r64_r64_effect_step 0x2018b7 0x4c 0xf7 (by decide) rfl)
      (add_r64_r64_effect_exact 0x2018b7 0x4c 0xf7 (by decide) rfl)
      h.pc b2018b7 rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.reg 7,.flags,.rip] : List Component); simp; simpa using ne) rfl))

def op2018ba : Op .commit :=
  writing 0x2018ba 0x2018c1 (.base 6 (.d32 0x211c28)) 8 (fun _ r k => (R r k 6).toNat < 256) (by
    intro c r k gd y hy
    change area (R r k 6 + BitVec.ofNat 64 0x211c28) 8 y at hy
    unfold area at hy
    rw [small_add (by omega)] at hy
    exact .inr (.inr (.inr (by omega)))) (by
    intro r k root o h wr hi
    obtain ⟨d,_,_,_,regs,f⟩ := Trap.store64Step o h 0x48 (by decide) (.base 6 (.d32 0x211c28)) (by decide) rfl rfl 7 b2018ba rfl wr hi
    exact ⟨d,f,regs⟩)

def op2018c1 : Op .commit :=
  straight 0x2018c1 0x2018c5 [6] (by
    intro r k root o h
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x2018c5
      (add_r64_imm8_effect_step 0x2018c1 0x48 0xc6 0x8 (by decide) rfl rfl)
      (add_r64_imm8_effect_exact 0x2018c1 0x48 0xc6 0x8 (by decide) rfl rfl)
      h.pc b2018c1 rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.reg 6,.flags,.rip] : List Component); simp; simpa using ne) rfl))

def op2018c5 : Op .commit :=
  straight 0x2018c5 0x2018c8 [] (by
    intro r k root o h
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x2018c8
      (cmp_r64_r64_effect_step 0x2018c5 0x48 0xf1 (by decide) rfl)
      (cmp_r64_r64_effect_exact 0x2018c5 0x48 0xf1 (by decide) rfl)
      h.pc b2018c5 rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.flags,.rip] : List Component); simp) rfl))

def op2018c8 : Op .commit :=
  ⟨0x2018c8,fun r k => if cc (stage r k) 5 then 0x2018b0 else 0x2018ca,fun _ _ _ => True,[],by
    intro c r k root o h _
    have v := cond8 o h 5 0xe6 _ rfl b2018c8 (by decide)
    exact ⟨v.dest,trailStill v.still,fun j _ => v.regs j⟩⟩

def op2018ca : Op .commit :=
  straight 0x2018ca 0x2018cd [1] (by
    intro r k root o h
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x2018cd
      (lea_r32_effect_step 0x2018ca 1 (.base 0 (.d8 0x1)) (by decide) rfl rfl)
      (lea_r32_effect_exact 0x2018ca 1 (.base 0 (.d8 0x1)) (by decide) rfl rfl)
      h.pc b2018ca rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.reg 1,.rip] : List Component); simp; simpa using ne) rfl))

def op2018cd : Op .commit :=
  straight 0x2018cd 0x2018d4 [] (by
    intro r k root o h
    have v := jump8 o h 0x5 b2018cd (by decide)
    exact ⟨v.toNext,fun j _ => v.regs j⟩)

def op2018cf : Op .commit :=
  straight 0x2018cf 0x2018d4 [1] (by
    intro r k root o h
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x2018d4
      (mov_r32_imm32_effect_step 0x2018cf 0xb9 (by unfold MovImmOpcode; decide) 0x1)
      (mov_r32_imm32_effect_exact 0x2018cf 0xb9 (by unfold MovImmOpcode; decide) 0x1)
      h.pc b2018cf rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.reg 1,.rip] : List Component); simp; simpa using ne) rfl))

def op2018d4 : Op .commit :=
  straight 0x2018d4 0x2018d6 [6] (by
    intro r k root o h
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x2018d6
      (mov_r32_r32_effect_step 0x2018d4 0xce rfl)
      (mov_r32_r32_effect_exact 0x2018d4 0xce rfl)
      h.pc b2018d4 rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.reg 6,.rip] : List Component); simp; simpa using ne) rfl))

def op2018d6 : Op .commit :=
  writing 0x2018d6 0x2018e2 (.abs (some 6) 3 0x211c20) 8 (fun _ r k => (R r k 6).toNat < 40) (by
    intro c r k gd y hy
    change area ((R r k 6 <<< 3) + BitVec.ofNat 64 0x211c20) 8 y at hy
    have val : (R r k 6 <<< 3).toNat = (R r k 6).toNat*8 := by
      rw [BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,Nat.mod_eq_of_lt (by omega)]
    unfold area at hy
    rw [small_add (by omega)] at hy
    exact .inr (.inr (.inr (by omega)))) (by
    intro r k root o h wr hi
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    let addr := (show AddrMode from (.abs (some 6) 3 0x211c20)).addr (stage r k) 0x2018e2
    have w : Writable (stage r k).external.ram addr 8 := by rw [stage_ram]; exact wr
    obtain ⟨_,st⟩ := store h 0x2018e2 ((0x0#32).signExtend 64) w
      (mov_m64_imm32_effect_step_data 0x2018d6 0x48 (by decide) (.abs (some 6) 3 0x211c20) (by decide) rfl rfl 0x0)
      (mov_m64_imm32_effect_exact_data 0x2018d6 0x48 (by decide) (.abs (some 6) 3 0x211c20) (by decide) rfl rfl 0x0)
      ⟨h.pc,w.valid root⟩ b2018d6 (Lift.applyWrites_mem_external _ _ _) rfl
      (by intro j; change _ ∉ [Component.mem _ _,.rip]; simp)
    exact rangeStore o h.covered st hi)

def op2018e2 : Op .commit :=
  straight 0x2018e2 0x2018e4 [] (by
    intro r k root o h
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x2018e4
      (cmp_r32_r32_effect_step 0x2018e2 0xd0 rfl)
      (cmp_r32_r32_effect_exact 0x2018e2 0xd0 rfl)
      h.pc b2018e2 rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.flags,.rip] : List Component); simp) rfl))

def op2018e4 : Op .commit :=
  ⟨0x2018e4,fun r k => if cc (stage r k) 3 then 0x20190d else 0x2018e6,fun _ _ _ => True,[],by
    intro c r k root o h _
    have v := cond8 o h 3 0x27 _ rfl b2018e4 (by decide)
    exact ⟨v.dest,trailStill v.still,fun j _ => v.regs j⟩⟩

def op2018e6 : Op .commit :=
  straight 0x2018e6 0x2018e8 [2] (by
    intro r k root o h
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x2018e8
      (mov_r32_r32_effect_step 0x2018e6 0xd2 rfl)
      (mov_r32_r32_effect_exact 0x2018e6 0xd2 rfl)
      h.pc b2018e6 rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.reg 2,.rip] : List Component); simp; simpa using ne) rfl))

def op2018e8 : Op .commit :=
  straight 0x2018e8 0x2018f0 [] (by
    intro r k root o h
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x2018f0
      (nop_m_effect_step 0x2018e8 [] (by decide) (by decide) (.sib 0 (some 0) 0 (.d32 0x0)) (by decide) rfl rfl)
      (nop_m_effect_exact 0x2018e8 [] (by decide) (by decide) (.sib 0 (some 0) 0 (.d32 0x0)) (by decide) rfl rfl)
      h.pc b2018e8 rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.rip] : List Component); simp) rfl))

def op2018f0 : Op .commit :=
  straight 0x2018f0 0x2018f2 [1] (by
    intro r k root o h
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x2018f2
      (inc_r32_effect_step 0x2018f0 0xc1 rfl rfl)
      (inc_r32_effect_exact 0x2018f0 0xc1 rfl rfl)
      h.pc b2018f0 rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.reg 1,.flags,.rip] : List Component); simp; simpa using ne) rfl))

def op2018f2 : Op .commit :=
  reading 0x2018f2 0x2018fa (.abs (some 0) 3 0x211b20) 8 [6] (by
    intro r k root o h rd
    have b := rd.busData
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x2018fa
      (mov_r64_m64_effect_step_data 0x2018f2 0x48 (by decide) 6 (.abs (some 0) 3 0x211b20) (by decide) rfl rfl)
      (mov_r64_m64_effect_exact_data 0x2018f2 0x48 (by decide) 6 (.abs (some 0) 3 0x211b20) (by decide) rfl rfl)
      ⟨h.pc,b.limit,b⟩ b2018f2 rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.reg 6,.rip] : List Component); simp; simpa using ne) rfl))

def op2018fa : Op .commit :=
  straight 0x2018fa 0x2018fd [6] (by
    intro r k root o h
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x2018fd
      (add_r64_r64_effect_step 0x2018fa 0x4c 0xf6 (by decide) rfl)
      (add_r64_r64_effect_exact 0x2018fa 0x4c 0xf6 (by decide) rfl)
      h.pc b2018fa rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.reg 6,.flags,.rip] : List Component); simp; simpa using ne) rfl))

def op2018fd : Op .commit :=
  writing 0x2018fd 0x201905 (.abs (some 1) 3 0x211c20) 8 (fun _ r k => (R r k 1).toNat < 40) (by
    intro c r k gd y hy
    change area ((R r k 1 <<< 3) + BitVec.ofNat 64 0x211c20) 8 y at hy
    have val : (R r k 1 <<< 3).toNat = (R r k 1).toNat*8 := by
      rw [BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,Nat.mod_eq_of_lt (by omega)]
    unfold area at hy
    rw [small_add (by omega)] at hy
    exact .inr (.inr (.inr (by omega)))) (by
    intro r k root o h wr hi
    obtain ⟨d,_,_,_,regs,f⟩ := Trap.store64Step o h 0x48 (by decide) (.abs (some 1) 3 0x211c20) (by decide) rfl rfl 6 b2018fd rfl wr hi
    exact ⟨d,f,regs⟩)

def op201905 : Op .commit :=
  straight 0x201905 0x201908 [0] (by
    intro r k root o h
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x201908
      (inc_r64_effect_step 0x201905 0x48 0xc0 (by decide) rfl rfl)
      (inc_r64_effect_exact 0x201905 0x48 0xc0 (by decide) rfl rfl)
      h.pc b201905 rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.reg 0,.flags,.rip] : List Component); simp; simpa using ne) rfl))

def op201908 : Op .commit :=
  straight 0x201908 0x20190b [] (by
    intro r k root o h
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x20190b
      (cmp_r64_r64_effect_step 0x201908 0x48 0xc2 (by decide) rfl)
      (cmp_r64_r64_effect_exact 0x201908 0x48 0xc2 (by decide) rfl)
      h.pc b201908 rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.flags,.rip] : List Component); simp) rfl))

def op20190b : Op .commit :=
  ⟨0x20190b,fun r k => if cc (stage r k) 5 then 0x2018f0 else 0x20190d,fun _ _ _ => True,[],by
    intro c r k root o h _
    have v := cond8 o h 5 0xe3 _ rfl b20190b (by decide)
    exact ⟨v.dest,trailStill v.still,fun j _ => v.regs j⟩⟩

def op20190d : Op .commit :=
  straight 0x20190d 0x201910 [0] (by
    intro r k root o h
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x201910
      (lea_r32_effect_step 0x20190d 0 (.base 1 (.d8 0x1)) (by decide) rfl rfl)
      (lea_r32_effect_exact 0x20190d 0 (.base 1 (.d8 0x1)) (by decide) rfl rfl)
      h.pc b20190d rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.reg 0,.rip] : List Component); simp; simpa using ne) rfl))

def op201910 : Op .commit :=
  straight 0x201910 0x201913 [2] (by
    intro r k root o h
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x201913
      (lea_r32_effect_step 0x201910 2 (.base 1 (.d8 0x2)) (by decide) rfl rfl)
      (lea_r32_effect_exact 0x201910 2 (.base 1 (.d8 0x2)) (by decide) rfl rfl)
      h.pc b201910 rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.reg 2,.rip] : List Component); simp; simpa using ne) rfl))

def op201913 : Op .commit :=
  straight 0x201913 0x201915 [0] (by
    intro r k root o h
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x201915
      (mov_r32_r32_effect_step 0x201913 0xc0 rfl)
      (mov_r32_r32_effect_exact 0x201913 0xc0 rfl)
      h.pc b201913 rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.reg 0,.rip] : List Component); simp; simpa using ne) rfl))

def op201915 : Op .commit :=
  writing 0x201915 0x201921 (.abs (some 0) 3 0x211c20) 8 (fun _ r k => (R r k 0).toNat < 40) (by
    intro c r k gd y hy
    change area ((R r k 0 <<< 3) + BitVec.ofNat 64 0x211c20) 8 y at hy
    have val : (R r k 0 <<< 3).toNat = (R r k 0).toNat*8 := by
      rw [BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,Nat.mod_eq_of_lt (by omega)]
    unfold area at hy
    rw [small_add (by omega)] at hy
    exact .inr (.inr (.inr (by omega)))) (by
    intro r k root o h wr hi
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    let addr := (show AddrMode from (.abs (some 0) 3 0x211c20)).addr (stage r k) 0x201921
    have w : Writable (stage r k).external.ram addr 8 := by rw [stage_ram]; exact wr
    obtain ⟨_,st⟩ := store h 0x201921 ((0x0#32).signExtend 64) w
      (mov_m64_imm32_effect_step_data 0x201915 0x48 (by decide) (.abs (some 0) 3 0x211c20) (by decide) rfl rfl 0x0)
      (mov_m64_imm32_effect_exact_data 0x201915 0x48 (by decide) (.abs (some 0) 3 0x211c20) (by decide) rfl rfl 0x0)
      ⟨h.pc,w.valid root⟩ b201915 (Lift.applyWrites_mem_external _ _ _) rfl
      (by intro j; change _ ∉ [Component.mem _ _,.rip]; simp)
    exact rangeStore o h.covered st hi)

def op201921 : Op .commit :=
  straight 0x201921 0x201924 [0] (by
    intro r k root o h
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x201924
      (lea_r32_effect_step 0x201921 0 (.base 1 (.d8 0x3)) (by decide) rfl rfl)
      (lea_r32_effect_exact 0x201921 0 (.base 1 (.d8 0x3)) (by decide) rfl rfl)
      h.pc b201921 rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.reg 0,.rip] : List Component); simp; simpa using ne) rfl))

def op201924 : Op .commit :=
  writing 0x201924 0x201930 (.abs (some 2) 3 0x211c20) 8 (fun _ r k => (R r k 2).toNat < 40) (by
    intro c r k gd y hy
    change area ((R r k 2 <<< 3) + BitVec.ofNat 64 0x211c20) 8 y at hy
    have val : (R r k 2 <<< 3).toNat = (R r k 2).toNat*8 := by
      rw [BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,Nat.mod_eq_of_lt (by omega)]
    unfold area at hy
    rw [small_add (by omega)] at hy
    exact .inr (.inr (.inr (by omega)))) (by
    intro r k root o h wr hi
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    let addr := (show AddrMode from (.abs (some 2) 3 0x211c20)).addr (stage r k) 0x201930
    have w : Writable (stage r k).external.ram addr 8 := by rw [stage_ram]; exact wr
    obtain ⟨_,st⟩ := store h 0x201930 ((0x0#32).signExtend 64) w
      (mov_m64_imm32_effect_step_data 0x201924 0x48 (by decide) (.abs (some 2) 3 0x211c20) (by decide) rfl rfl 0x0)
      (mov_m64_imm32_effect_exact_data 0x201924 0x48 (by decide) (.abs (some 2) 3 0x211c20) (by decide) rfl rfl 0x0)
      ⟨h.pc,w.valid root⟩ b201924 (Lift.applyWrites_mem_external _ _ _) rfl
      (by intro j; change _ ∉ [Component.mem _ _,.rip]; simp)
    exact rangeStore o h.covered st hi)

def op201930 : Op .commit :=
  straight 0x201930 0x201933 [1] (by
    intro r k root o h
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x201933
      (add_r32_imm8_effect_step 0x201930 0xc1 0x4 rfl rfl)
      (add_r32_imm8_effect_exact 0x201930 0xc1 0x4 rfl rfl)
      h.pc b201930 rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.reg 1,.flags,.rip] : List Component); simp; simpa using ne) rfl))

def op201933 : Op .commit :=
  writing 0x201933 0x20193f (.abs (some 0) 3 0x211c20) 8 (fun _ r k => (R r k 0).toNat < 40) (by
    intro c r k gd y hy
    change area ((R r k 0 <<< 3) + BitVec.ofNat 64 0x211c20) 8 y at hy
    have val : (R r k 0 <<< 3).toNat = (R r k 0).toNat*8 := by
      rw [BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,Nat.mod_eq_of_lt (by omega)]
    unfold area at hy
    rw [small_add (by omega)] at hy
    exact .inr (.inr (.inr (by omega)))) (by
    intro r k root o h wr hi
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    let addr := (show AddrMode from (.abs (some 0) 3 0x211c20)).addr (stage r k) 0x20193f
    have w : Writable (stage r k).external.ram addr 8 := by rw [stage_ram]; exact wr
    obtain ⟨_,st⟩ := store h 0x20193f ((0x0#32).signExtend 64) w
      (mov_m64_imm32_effect_step_data 0x201933 0x48 (by decide) (.abs (some 0) 3 0x211c20) (by decide) rfl rfl 0x0)
      (mov_m64_imm32_effect_exact_data 0x201933 0x48 (by decide) (.abs (some 0) 3 0x211c20) (by decide) rfl rfl 0x0)
      ⟨h.pc,w.valid root⟩ b201933 (Lift.applyWrites_mem_external _ _ _) rfl
      (by intro j; change _ ∉ [Component.mem _ _,.rip]; simp)
    exact rangeStore o h.covered st hi)

def op20193f : Op .commit :=
  straight 0x20193f 0x201943 [1] (by
    intro r k root o h
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x201943
      (shl_r64_imm8_effect_step 0x20193f 0x48 0xe1 0x3 (by decide) rfl rfl)
      (shl_r64_imm8_effect_exact 0x20193f 0x48 0xe1 0x3 (by decide) rfl rfl)
      h.pc b20193f rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.reg 1,.flags,.rip] : List Component); simp; simpa using ne) rfl))

def op201943 : Op .commit :=
  straight 0x201943 0x201946 [14] (by
    intro r k root o h
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x201946
      (sub_r64_r64_effect_step 0x201943 0x49 0xce (by decide) rfl)
      (sub_r64_r64_effect_exact 0x201943 0x49 0xce (by decide) rfl)
      h.pc b201943 rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.reg 14,.flags,.rip] : List Component); simp; simpa using ne) rfl))

def op201946 : Op .commit :=
  straight 0x201946 0x20194a [14] (by
    intro r k root o h
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x20194a
      (and_r64_imm8_effect_step 0x201946 0x49 0xe6 0xf0 (by decide) rfl rfl)
      (and_r64_imm8_effect_exact 0x201946 0x49 0xe6 0xf0 (by decide) rfl rfl)
      h.pc b201946 rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.reg 14,.flags,.rip] : List Component); simp; simpa using ne) rfl))

def op20194a : Op .commit :=
  straight 0x20194a 0x20194f [2] (by
    intro r k root o h
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x20194f
      (mov_r32_imm32_effect_step 0x20194a 0xba (by unfold MovImmOpcode; decide) 0x211c20)
      (mov_r32_imm32_effect_exact 0x20194a 0xba (by unfold MovImmOpcode; decide) 0x211c20)
      h.pc b20194a rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.reg 2,.rip] : List Component); simp; simpa using ne) rfl))

def op20194f : Op .commit :=
  straight 0x20194f 0x201952 [7] (by
    intro r k root o h
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x201952
      (mov_r64_r64_effect_step 0x20194f 0x48 0xdf (by decide) rfl)
      (mov_r64_r64_effect_exact 0x20194f 0x48 0xdf (by decide) rfl)
      h.pc b20194f rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.reg 7,.rip] : List Component); simp; simpa using ne) rfl))

def op201952 : Op .commit :=
  writing 0x201952 0x201956 (.base 5 (.d8 0xd0)) 8 frame (by
    intro c r k gd y hy
    exact frameRange gd 48 8 (by decide) (by decide) y (by
      change area (R r k 5 + (0xd0#8).signExtend 64) 8 y at hy
      rw [BitVec.sub_eq_add_neg]
      exact hy)) (by
    intro r k root o h wr hi
    obtain ⟨d,_,_,_,regs,f⟩ := Trap.store64Step o h 0x4c (by decide) (.base 5 (.d8 0xd0)) (by decide) rfl rfl 6 b201952 rfl wr hi
    exact ⟨d,f,regs⟩)

def op201956 : Op .commit :=
  straight 0x201956 0x201959 [6] (by
    intro r k root o h
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x201959
      (mov_r64_r64_effect_step 0x201956 0x4c 0xf6 (by decide) rfl)
      (mov_r64_r64_effect_exact 0x201956 0x4c 0xf6 (by decide) rfl)
      h.pc b201956 rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.reg 6,.rip] : List Component); simp; simpa using ne) rfl))

def op201959 : Op .commit :=
  pushing 0x201959 0x205b90 (fun _ _ => 0x20195e) (fun o h v => call o h rfl v 0x4232 b201959 (by decide))

def op20195e : Op .commit :=
  straight 0x20195e 0x201961 [] (by
    intro r k root o h
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x201961
      (test_r64_r64_effect_step 0x20195e 0x48 0xc0 (by decide) rfl)
      (test_r64_r64_effect_exact 0x20195e 0x48 0xc0 (by decide) rfl)
      h.pc b20195e rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.flags,.rip] : List Component); simp) rfl))

def op201961 : Op .commit :=
  straight 0x201961 0x201968 [12] (by
    intro r k root o h
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x201968
      (mov_r64_imm32_effect_step 0x201961 0x49 0xc4 (by decide) rfl rfl 0xfffffff2)
      (mov_r64_imm32_effect_exact 0x201961 0x49 0xc4 (by decide) rfl rfl 0xfffffff2)
      h.pc b201961 rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.reg 12,.rip] : List Component); simp; simpa using ne) rfl))

def op201968 : Op .commit :=
  straight 0x201968 0x20196c [12] (by
    intro r k root o h
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x20196c
      (cmov_r64_r64_effect_step 0x201968 4 0x4c (by decide) 0xe0 rfl (cc (stage r k) 4))
      (cmov_r64_r64_effect_exact 0x201968 4 0x4c (by decide) 0xe0 rfl (cc (stage r k) 4))
      ⟨h.pc,rfl⟩ b201968 rfl rfl
    refine ⟨Fetched.advance edge o,?_⟩
    intro j ne
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j)
      (by change _ ∉ ([.reg 12,.rip] : List Component); simp; simpa using ne) rfl))

def op20196c : Op .commit :=
  straight 0x20196c 0x2017a7 [] (by
    intro r k root o h
    have v := jump32 o h 0xfffffe36 b20196c (by decide)
    exact ⟨v.toNext,fun j _ => v.regs j⟩)

end JobChannel.HTTPS.Agent.Low.ElfExec
