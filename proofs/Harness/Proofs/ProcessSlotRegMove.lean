import Harness.Proofs.ProcessSlotRegMoveSpec
import Harness.Proofs.ProcessSlotLeaAndImmediateMove
import Kernel.Proofs.UserStepRegMove
import Harness.Proofs.ProcessPinned

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

namespace Harness.Proofs.ProcessSlotTransport.RegMove
open X86 X86.Helpers X86.Machine X86Proofs
open X86.UserProcess (codeRange)
open Kernel.Spec Kernel.Spec.Execution
open Kernel.Proofs.Direct (pin input bindAt pin_eq_pinned)
open Kernel.Proofs.Direct.UserStepBus (ArmedEffect userFetchModel)
open JobChannel.Startup
open scoped JobChannel.Startup.Virtual X86.Machine.Hardware

private theorem read {σ τ : Type} [PhysicalMemory σ] [PhysicalMemory τ] {known : Nat → Bool}
    {s : X86.State σ} {u : X86.State τ} (h : RegAgree known s u)
    (n : Nat) (hi : BitVec 1) (lo : BitVec 3) :
    (Operand.reg (gprNumber 0 hi lo) : Operand n).read s =
      (Operand.reg (gprNumber 0 hi lo) : Operand n).read u := by
  have g := h.gpr ⟨_, gprNumber_zero_lt hi lo⟩
  unfold Operand.read
  simp only [gprIndex, Fin.getElem_fin]
  rw [g]

private theorem move {bytes : List UInt8}
    (effect : ∀ {σ : Type} [PhysicalMemory σ], BitVec 64 → X86.State σ → Effect)
    (gRun : ∀ {σ : Type} [PhysicalMemory σ] [Bindings]
      [Translate_Linear_To_Physical.Semantics σ] [Handle_Vectored_Event.Semantics σ]
      [MemoryModel σ] (pc : BitVec 64),
      StepEffect (σ := σ) (fun s => s.RIP = pc) (codeRange pc bytes) (effect pc))
    (pRun : ∀ {σ : Type} [PhysicalMemory σ] [Bindings]
      [Translate_Linear_To_Physical.Semantics σ] [Handle_Vectored_Event.Semantics σ]
      [MemoryModel σ] (pc : BitVec 64),
      ArmedEffect (σ := σ) (fun s => s.RIP = pc) (codeRange pc bytes) (effect pc))
    (same : ∀ {σ τ : Type} [PhysicalMemory σ] [PhysicalMemory τ] {known : Nat → Bool}
      {s : X86.State σ} {u : X86.State τ} (pc : BitVec 64),
      RegAgree known s u → effect pc s = effect pc u)
    (writes : ∀ {σ : Type} [PhysicalMemory σ] (pc : BitVec 64) (s : X86.State σ),
      ∃ (d : BitVec 5) (v : BitVec 64),
        (effect pc s).writes = [⟨(Operand.reg d : Operand 64), v⟩] ∧ d.toNat < 16 ∧
        (effect pc s).flags = none) : Step bytes := by
  intro home live guest w e sig b j p s t known boot cov user step event clear mapped ready
    agree code gstep
  let x := steppedWith e sig b j
  have rb : RegAgree known s (input e x) := (agree.raise (sig j)).regs.bus _
  obtain ⟨d,v,hw,hd,hf⟩ := writes s.RIP (input e x)
  obtain ⟨simple,noMem⟩ := oneWrite hw hd
  have out := formStep (guest := guest) (home := home) (live := live)
    (preG := fun s' => s'.RIP = s.RIP) (preP := fun s' => s'.RIP = s.RIP)
    (bytes := bytes) (effG := effect s.RIP) (effP := effect s.RIP)
    (gRun s.RIP) (by
      letI : Bindings := bindAt e x
      letI := userFetchModel live p
      exact pRun s.RIP)
    rfl rb.rip.symm (same s.RIP rb) simple noMem boot cov user step event clear mapped ready
    agree code gstep
  have kept : after known (effect s.RIP (input e x)) = known := by
    funext i
    simp only [after, hf, ite_self]
  rw [kept] at out
  exact out

set_option maxHeartbeats 10000000 in
theorem transport : Transport := by
  intro bytes h
  cases h with
  | mov_r32_r32 modrm hmod =>
    exact move
      (fun pc => movR32R32Effect pc 2 (gprNumber 0 0 (modrmRm modrm))
          (gprNumber 0 0 (modrmReg modrm)))
      (fun pc => mov_r32_r32_effect_step pc modrm hmod)
      (fun pc => Kernel.Proofs.Direct.UserStepBus.Lib.X86Proofs.mov_r32_r32_effect_step
        pc modrm hmod)
      (fun _ h => by simp only [movR32R32Effect, read h])
      (fun _ _ => ⟨_, _, rfl, gprNumber_zero_lt _ _, rfl⟩)
  | mov_r32_r32_rex rex modrm hrex hmod =>
    exact move
      (fun pc => movR32R32Effect pc 3 (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm))
          (gprNumber 0 (rexR rex.toBitVec) (modrmReg modrm)))
      (fun pc => mov_r32_r32_rex_effect_step pc rex modrm hrex hmod)
      (fun pc => Kernel.Proofs.Direct.UserStepBus.Lib.X86Proofs.mov_r32_r32_rex_effect_step
        pc rex modrm hrex hmod)
      (fun _ h => by simp only [movR32R32Effect, read h])
      (fun _ _ => ⟨_, _, rfl, gprNumber_zero_lt _ _, rfl⟩)
  | mov_r64_r64 rex modrm hrex hmod =>
    intro home live guest w e sig b j p s t known
    exact movRRStep (guest := guest) (home := home) (live := live) (sig := sig)
      (j := j) (p := p) (s := s) (t := t) rex modrm hrex hmod
  | lea_r64 rex hrex reg am hv hx hb =>
    intro home live guest w e sig b j p s t known
    exact leaStep (guest := guest) (home := home) (live := live) (sig := sig)
      (j := j) (p := p) (s := s) (t := t) rex hrex reg am hv hx hb
  | lea_r32 reg am hv hx hb =>
    exact move
      (fun pc => leaR32Effect pc (2 + am.tail.length) (gprNumber 0 0 reg)
          am)
      (fun pc => lea_r32_effect_step pc reg am hv hx hb)
      (fun pc => Kernel.Proofs.Direct.UserStepBus.Lib.X86Proofs.lea_r32_effect_step
        pc reg am hv hx hb)
      (fun _ h => by simp only [leaR32Effect, h.addr])
      (fun _ _ => ⟨_, _, rfl, gprNumber_zero_lt _ _, rfl⟩)
  | lea_r32_rex rex hrex reg am hv hx hb =>
    exact move
      (fun pc => leaR32Effect pc (3 + am.tail.length)
          (gprNumber 0 (rexR rex.toBitVec) reg)
          am)
      (fun pc => lea_r32_rex_effect_step pc rex hrex reg am hv hx hb)
      (fun pc => Kernel.Proofs.Direct.UserStepBus.Lib.X86Proofs.lea_r32_rex_effect_step
        pc rex hrex reg am hv hx hb)
      (fun _ h => by simp only [leaR32Effect, h.addr])
      (fun _ _ => ⟨_, _, rfl, gprNumber_zero_lt _ _, rfl⟩)
  | mov_r32_imm32 op hop imm =>
    intro home live guest w e sig b j p s t known
    exact movR32ImmStep (guest := guest) (home := home) (live := live) (sig := sig)
      (j := j) (p := p) (s := s) (t := t) op hop imm
  | mov_r32_imm32_rex rex op hrex hop imm =>
    exact move
      (fun pc => movR32Imm32Effect pc 6 (gprNumber 0 (rexB rex.toBitVec) (opcodeReg op))
          imm)
      (fun pc => mov_r32_imm32_rex_effect_step pc rex op hrex hop imm)
      (fun pc => Kernel.Proofs.Direct.UserStepBus.Lib.X86Proofs.mov_r32_imm32_rex_effect_step
        pc rex op hrex hop imm)
      (fun _ _ => rfl)
      (fun _ _ => ⟨_, _, rfl, gprNumber_zero_lt _ _, rfl⟩)
  | mov_r64_imm32 rex modrm hrex hmod hreg imm =>
    exact move
      (fun pc => movR64Imm32Effect pc (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm))
          imm)
      (fun pc => mov_r64_imm32_effect_step pc rex modrm hrex hmod hreg imm)
      (fun pc => Kernel.Proofs.Direct.UserStepBus.Lib.X86Proofs.mov_r64_imm32_effect_step
        pc rex modrm hrex hmod hreg imm)
      (fun _ _ => rfl)
      (fun _ _ => ⟨_, _, rfl, gprNumber_zero_lt _ _, rfl⟩)
  | mov_r64_imm64 rex op hrex hop imm =>
    exact move
      (fun pc => movR64Imm64Effect pc (gprNumber 0 (rexB rex.toBitVec) (opcodeReg op))
          imm)
      (fun pc => mov_r64_imm64_effect_step pc rex op hrex hop imm)
      (fun pc => Kernel.Proofs.Direct.UserStepBus.Lib.X86Proofs.mov_r64_imm64_effect_step
        pc rex op hrex hop imm)
      (fun _ _ => rfl)
      (fun _ _ => ⟨_, _, rfl, gprNumber_zero_lt _ _, rfl⟩)
  | mov_r8_r8 modrm hmod hreg hrm =>
    exact move
      (fun pc => movR8R8Effect pc 2 (gprNumber 0 0 (modrmRm modrm))
          (gprNumber 0 0 (modrmReg modrm)))
      (fun pc => mov_r8_r8_effect_step pc modrm hmod hreg hrm)
      (fun pc => Kernel.Proofs.Direct.UserStepBus.Lib.X86Proofs.mov_r8_r8_effect_step
        pc modrm hmod hreg hrm)
      (fun _ h => by simp only [movR8R8Effect, read h])
      (fun _ _ => ⟨_, _, rfl, gprNumber_zero_lt _ _, rfl⟩)
  | mov_r8_r8_rex rex hr modrm hmod =>
    exact move
      (fun pc => movR8R8Effect pc 3 (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm))
          (gprNumber 0 (rexR rex.toBitVec) (modrmReg modrm)))
      (fun pc => mov_r8_r8_rex_effect_step pc rex hr modrm hmod)
      (fun pc => Kernel.Proofs.Direct.UserStepBus.Lib.X86Proofs.mov_r8_r8_rex_effect_step
        pc rex hr modrm hmod)
      (fun _ h => by simp only [movR8R8Effect, read h])
      (fun _ _ => ⟨_, _, rfl, gprNumber_zero_lt _ _, rfl⟩)
  | mov_r16_r16 modrm hmod =>
    exact move
      (fun pc => movR16R16Effect pc 3 (gprNumber 0 0 (modrmRm modrm))
          (gprNumber 0 0 (modrmReg modrm)))
      (fun pc => mov_r16_r16_effect_step pc modrm hmod)
      (fun pc => Kernel.Proofs.Direct.UserStepBus.Lib.X86Proofs.mov_r16_r16_effect_step
        pc modrm hmod)
      (fun _ h => by simp only [movR16R16Effect, read h])
      (fun _ _ => ⟨_, _, rfl, gprNumber_zero_lt _ _, rfl⟩)
  | mov_r16_r16_rex rex hrex modrm hmod =>
    exact move
      (fun pc => movR16R16Effect pc 4 (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm))
          (gprNumber 0 (rexR rex.toBitVec) (modrmReg modrm)))
      (fun pc => mov_r16_r16_rex_effect_step pc rex hrex modrm hmod)
      (fun pc => Kernel.Proofs.Direct.UserStepBus.Lib.X86Proofs.mov_r16_r16_rex_effect_step
        pc rex hrex modrm hmod)
      (fun _ h => by simp only [movR16R16Effect, read h])
      (fun _ _ => ⟨_, _, rfl, gprNumber_zero_lt _ _, rfl⟩)
  | mov_r8_imm8 op hop imm =>
    exact move
      (fun pc => movR8Imm8Effect pc 2 (gprNumber 0 0 (opcodeReg op)) imm)
      (fun pc => mov_r8_imm8_effect_step pc op hop imm)
      (fun pc => Kernel.Proofs.Direct.UserStepBus.Lib.X86Proofs.mov_r8_imm8_effect_step
        pc op hop imm)
      (fun _ h => by simp only [movR8Imm8Effect, read h])
      (fun _ _ => ⟨_, _, rfl, gprNumber_zero_lt _ _, rfl⟩)
  | mov_r8_imm8_rex rex hr op hop imm =>
    exact move
      (fun pc => movR8Imm8Effect pc 3
          (gprNumber 0 (rexB rex.toBitVec) (opcodeReg op)) imm)
      (fun pc => mov_r8_imm8_rex_effect_step pc rex hr op hop imm)
      (fun pc => Kernel.Proofs.Direct.UserStepBus.Lib.X86Proofs.mov_r8_imm8_rex_effect_step
        pc rex hr op hop imm)
      (fun _ h => by simp only [movR8Imm8Effect, read h])
      (fun _ _ => ⟨_, _, rfl, gprNumber_zero_lt _ _, rfl⟩)
  | mov_r16_imm16 op hop imm =>
    exact move
      (fun pc => movR16Imm16Effect pc 4 (gprNumber 0 0 (opcodeReg op)) imm)
      (fun pc => mov_r16_imm16_effect_step pc op hop imm)
      (fun pc => Kernel.Proofs.Direct.UserStepBus.Lib.X86Proofs.mov_r16_imm16_effect_step
        pc op hop imm)
      (fun _ h => by simp only [movR16Imm16Effect, read h])
      (fun _ _ => ⟨_, _, rfl, gprNumber_zero_lt _ _, rfl⟩)
  | mov_r16_imm16_rex rex hrex op hop imm =>
    exact move
      (fun pc => movR16Imm16Effect pc 5
          (gprNumber 0 (rexB rex.toBitVec) (opcodeReg op)) imm)
      (fun pc => mov_r16_imm16_rex_effect_step pc rex hrex op hop imm)
      (fun pc => Kernel.Proofs.Direct.UserStepBus.Lib.X86Proofs.mov_r16_imm16_rex_effect_step
        pc rex hrex op hop imm)
      (fun _ h => by simp only [movR16Imm16Effect, read h])
      (fun _ _ => ⟨_, _, rfl, gprNumber_zero_lt _ _, rfl⟩)
  | movzx_r32_r16 modrm hmod =>
    exact move
      (fun pc => movzxR32R16Effect pc 3 (gprNumber 0 0 (modrmReg modrm))
          (gprNumber 0 0 (modrmRm modrm)))
      (fun pc => movzx_r32_r16_effect_step pc modrm hmod)
      (fun pc => Kernel.Proofs.Direct.UserStepBus.Lib.X86Proofs.movzx_r32_r16_effect_step
        pc modrm hmod)
      (fun _ h => by simp only [movzxR32R16Effect, read h])
      (fun _ _ => ⟨_, _, rfl, gprNumber_zero_lt _ _, rfl⟩)
  | movzx_r32_r16_rex rex hrex modrm hmod =>
    exact move
      (fun pc => movzxR32R16Effect pc 4
          (gprNumber 0 (rexR rex.toBitVec) (modrmReg modrm))
          (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm)))
      (fun pc => movzx_r32_r16_rex_effect_step pc rex hrex modrm hmod)
      (fun pc => Kernel.Proofs.Direct.UserStepBus.Lib.X86Proofs.movzx_r32_r16_rex_effect_step
        pc rex hrex modrm hmod)
      (fun _ h => by simp only [movzxR32R16Effect, read h])
      (fun _ _ => ⟨_, _, rfl, gprNumber_zero_lt _ _, rfl⟩)
  | movzx_r32_r8 modrm hmod hrm =>
    exact move
      (fun pc => movzxR32R8Effect pc 3 (gprNumber 0 0 (modrmReg modrm))
          (gprNumber 0 0 (modrmRm modrm)))
      (fun pc => movzx_r32_r8_effect_step pc modrm hmod hrm)
      (fun pc => Kernel.Proofs.Direct.UserStepBus.Lib.X86Proofs.movzx_r32_r8_effect_step
        pc modrm hmod hrm)
      (fun _ h => by simp only [movzxR32R8Effect, read h])
      (fun _ _ => ⟨_, _, rfl, gprNumber_zero_lt _ _, rfl⟩)
  | movzx_r32_r8_rex rex hrex modrm hmod =>
    exact move
      (fun pc => movzxR32R8Effect pc 4
          (gprNumber 0 (rexR rex.toBitVec) (modrmReg modrm))
          (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm)))
      (fun pc => movzx_r32_r8_rex_effect_step pc rex hrex modrm hmod)
      (fun pc => Kernel.Proofs.Direct.UserStepBus.Lib.X86Proofs.movzx_r32_r8_rex_effect_step
        pc rex hrex modrm hmod)
      (fun _ h => by simp only [movzxR32R8Effect, read h])
      (fun _ _ => ⟨_, _, rfl, gprNumber_zero_lt _ _, rfl⟩)
  | movzx_r64_r8 rex hrex modrm hmod =>
    exact move
      (fun pc => movzxR32R8Effect pc 4
          (gprNumber 0 (rexR rex.toBitVec) (modrmReg modrm))
          (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm)))
      (fun pc => movzx_r64_r8_effect_step pc rex hrex modrm hmod)
      (fun pc => Kernel.Proofs.Direct.UserStepBus.Lib.X86Proofs.movzx_r64_r8_effect_step
        pc rex hrex modrm hmod)
      (fun _ h => by simp only [movzxR32R8Effect, read h])
      (fun _ _ => ⟨_, _, rfl, gprNumber_zero_lt _ _, rfl⟩)
  | movzx_r64_r16 rex hrex modrm hmod =>
    exact move
      (fun pc => movzxR32R16Effect pc 4
          (gprNumber 0 (rexR rex.toBitVec) (modrmReg modrm))
          (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm)))
      (fun pc => movzx_r64_r16_effect_step pc rex hrex modrm hmod)
      (fun pc => Kernel.Proofs.Direct.UserStepBus.Lib.X86Proofs.movzx_r64_r16_effect_step
        pc rex hrex modrm hmod)
      (fun _ h => by simp only [movzxR32R16Effect, read h])
      (fun _ _ => ⟨_, _, rfl, gprNumber_zero_lt _ _, rfl⟩)
  | movzx_r16_r8 modrm hmod hrm =>
    exact move
      (fun pc => movzxR16R8Effect pc 4 (gprNumber 0 0 (modrmReg modrm))
          (gprNumber 0 0 (modrmRm modrm)))
      (fun pc => movzx_r16_r8_effect_step pc modrm hmod hrm)
      (fun pc => Kernel.Proofs.Direct.UserStepBus.Lib.X86Proofs.movzx_r16_r8_effect_step
        pc modrm hmod hrm)
      (fun _ h => by simp only [movzxR16R8Effect, read h])
      (fun _ _ => ⟨_, _, rfl, gprNumber_zero_lt _ _, rfl⟩)
  | movzx_r16_r8_rex rex hrex modrm hmod =>
    exact move
      (fun pc => movzxR16R8Effect pc 5
          (gprNumber 0 (rexR rex.toBitVec) (modrmReg modrm))
          (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm)))
      (fun pc => movzx_r16_r8_rex_effect_step pc rex hrex modrm hmod)
      (fun pc => Kernel.Proofs.Direct.UserStepBus.Lib.X86Proofs.movzx_r16_r8_rex_effect_step
        pc rex hrex modrm hmod)
      (fun _ h => by simp only [movzxR16R8Effect, read h])
      (fun _ _ => ⟨_, _, rfl, gprNumber_zero_lt _ _, rfl⟩)
  | movsx_r32_r16 modrm hmod =>
    exact move
      (fun pc => movsxR32R16Effect pc 3 (gprNumber 0 0 (modrmReg modrm))
          (gprNumber 0 0 (modrmRm modrm)))
      (fun pc => movsx_r32_r16_effect_step pc modrm hmod)
      (fun pc => Kernel.Proofs.Direct.UserStepBus.Lib.X86Proofs.movsx_r32_r16_effect_step
        pc modrm hmod)
      (fun _ h => by simp only [movsxR32R16Effect, read h])
      (fun _ _ => ⟨_, _, rfl, gprNumber_zero_lt _ _, rfl⟩)
  | movsx_r32_r16_rex rex hrex modrm hmod =>
    exact move
      (fun pc => movsxR32R16Effect pc 4
          (gprNumber 0 (rexR rex.toBitVec) (modrmReg modrm))
          (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm)))
      (fun pc => movsx_r32_r16_rex_effect_step pc rex hrex modrm hmod)
      (fun pc => Kernel.Proofs.Direct.UserStepBus.Lib.X86Proofs.movsx_r32_r16_rex_effect_step
        pc rex hrex modrm hmod)
      (fun _ h => by simp only [movsxR32R16Effect, read h])
      (fun _ _ => ⟨_, _, rfl, gprNumber_zero_lt _ _, rfl⟩)
  | movsx_r32_r8 modrm hmod hrm =>
    exact move
      (fun pc => movsxR32R8Effect pc 3 (gprNumber 0 0 (modrmReg modrm))
          (gprNumber 0 0 (modrmRm modrm)))
      (fun pc => movsx_r32_r8_effect_step pc modrm hmod hrm)
      (fun pc => Kernel.Proofs.Direct.UserStepBus.Lib.X86Proofs.movsx_r32_r8_effect_step
        pc modrm hmod hrm)
      (fun _ h => by simp only [movsxR32R8Effect, read h])
      (fun _ _ => ⟨_, _, rfl, gprNumber_zero_lt _ _, rfl⟩)
  | movsx_r32_r8_rex rex hrex modrm hmod =>
    exact move
      (fun pc => movsxR32R8Effect pc 4
          (gprNumber 0 (rexR rex.toBitVec) (modrmReg modrm))
          (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm)))
      (fun pc => movsx_r32_r8_rex_effect_step pc rex hrex modrm hmod)
      (fun pc => Kernel.Proofs.Direct.UserStepBus.Lib.X86Proofs.movsx_r32_r8_rex_effect_step
        pc rex hrex modrm hmod)
      (fun _ h => by simp only [movsxR32R8Effect, read h])
      (fun _ _ => ⟨_, _, rfl, gprNumber_zero_lt _ _, rfl⟩)
  | movsx_r64_r8 rex hrex modrm hmod =>
    exact move
      (fun pc => movsxR64R8Effect pc 4
          (gprNumber 0 (rexR rex.toBitVec) (modrmReg modrm))
          (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm)))
      (fun pc => movsx_r64_r8_effect_step pc rex hrex modrm hmod)
      (fun pc => Kernel.Proofs.Direct.UserStepBus.Lib.X86Proofs.movsx_r64_r8_effect_step
        pc rex hrex modrm hmod)
      (fun _ h => by simp only [movsxR64R8Effect, read h])
      (fun _ _ => ⟨_, _, rfl, gprNumber_zero_lt _ _, rfl⟩)
  | movsx_r64_r16 rex hrex modrm hmod =>
    exact move
      (fun pc => movsxR64R16Effect pc 4
          (gprNumber 0 (rexR rex.toBitVec) (modrmReg modrm))
          (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm)))
      (fun pc => movsx_r64_r16_effect_step pc rex hrex modrm hmod)
      (fun pc => Kernel.Proofs.Direct.UserStepBus.Lib.X86Proofs.movsx_r64_r16_effect_step
        pc rex hrex modrm hmod)
      (fun _ h => by simp only [movsxR64R16Effect, read h])
      (fun _ _ => ⟨_, _, rfl, gprNumber_zero_lt _ _, rfl⟩)
  | movsx_r16_r8 modrm hmod hrm =>
    exact move
      (fun pc => movsxR16R8Effect pc 4 (gprNumber 0 0 (modrmReg modrm))
          (gprNumber 0 0 (modrmRm modrm)))
      (fun pc => movsx_r16_r8_effect_step pc modrm hmod hrm)
      (fun pc => Kernel.Proofs.Direct.UserStepBus.Lib.X86Proofs.movsx_r16_r8_effect_step
        pc modrm hmod hrm)
      (fun _ h => by simp only [movsxR16R8Effect, read h])
      (fun _ _ => ⟨_, _, rfl, gprNumber_zero_lt _ _, rfl⟩)
  | movsx_r16_r8_rex rex hrex modrm hmod =>
    exact move
      (fun pc => movsxR16R8Effect pc 5
          (gprNumber 0 (rexR rex.toBitVec) (modrmReg modrm))
          (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm)))
      (fun pc => movsx_r16_r8_rex_effect_step pc rex hrex modrm hmod)
      (fun pc => Kernel.Proofs.Direct.UserStepBus.Lib.X86Proofs.movsx_r16_r8_rex_effect_step
        pc rex hrex modrm hmod)
      (fun _ h => by simp only [movsxR16R8Effect, read h])
      (fun _ _ => ⟨_, _, rfl, gprNumber_zero_lt _ _, rfl⟩)
  | movsxd_r64_r32 rex hrex modrm hmod =>
    exact move
      (fun pc => movsxdR64R32Effect pc 3
          (gprNumber 0 (rexR rex.toBitVec) (modrmReg modrm))
          (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm)))
      (fun pc => movsxd_r64_r32_effect_step pc rex hrex modrm hmod)
      (fun pc => Kernel.Proofs.Direct.UserStepBus.Lib.X86Proofs.movsxd_r64_r32_effect_step
        pc rex hrex modrm hmod)
      (fun _ h => by simp only [movsxdR64R32Effect, read h])
      (fun _ _ => ⟨_, _, rfl, gprNumber_zero_lt _ _, rfl⟩)

theorem subsetReplay : SubsetReplay := by
  intro guest w e sig b j p home live hb
  dsimp only
  intro s t bytes known next cov user step event _ clear _ mapped ready agree formOK code gstep _
  obtain ⟨enc,keep⟩ := formOK
  have boot : Kernel.Spec.Guarantees.Booted pin w e b := by
    rw [pin_eq_pinned]
    exact hb
  obtain ⟨user',clear',root',mapped',agree'⟩ :=
    transport enc (guest := guest) (home := home) (live := live) (sig := sig)
      (j := j) (p := p) (s := s) (t := t) boot cov user step event clear mapped ready agree code gstep
  exact ⟨user',clear',root',mapped',agree'.mono keep⟩

theorem replay : Replay := by
  intro guest w e sig b j p home live hb
  dsimp only
  intro s t bytes known next cov user step event hMasked clear hRoot mapped ready agree formOK
  obtain ⟨enc,eq⟩ := formOK
  subst next
  exact subsetReplay guest w e sig b j p home live hb s t bytes known known
    cov user step event hMasked clear hRoot mapped ready agree ⟨enc,fun _ h => h⟩

end Harness.Proofs.ProcessSlotTransport.RegMove
