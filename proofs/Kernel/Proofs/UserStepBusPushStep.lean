import Kernel.Proofs.UserStepBusPushForm

namespace Kernel.Proofs.Direct.UserStepBus
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Machine (AddressSpace)
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

section Step
variable {σ : Type} [PhysicalMemory σ]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ]

omit events in
theorem push_r_form_of_push [Bindings] (t : X86.State σ) (ip : BitVec 64)
    (ctx : Instruction_Context) (opcode : BitVec 8)
    (hmode64 : ctx.is_mode64 = true) (hosz : ctx.osz_prefix_present = false)
    (hlock : ctx.lock_prefix_present = false) (hmode : In64BitMode t) (u : X86.State σ)
    (hpush : (X86.Instructions.Operations.PUSH 64
      ((Operand.reg (gprNumber ctx.rex_b4 ctx.rex_b3 (opcode.extractLsb' 0 3)) : Operand 64).read
        t)).run (withNextIP t ip) = (.ok (), u)) :
    (X86.Instructions.PUSH_GPRv_50_0 ip ctx opcode).run t = (.ok (), u) := by
  simp only [Operand.read_reg64] at hpush
  have hw1 : ∀ w : BitVec 1, w = 0 ∨ w = 1 := by decide
  have hcontext : ({ ctx with
      is_mode64 := true, osz_prefix_present := false, lock_prefix_present := false,
      rex_w := ctx.rex_w } : Instruction_Context) = ctx := by
    cases ctx
    simp_all
  rw [← hcontext]
  generalize ctx.rex_w = w
  rcases hw1 w with rfl | rfl <;>
  · unfold X86.Instructions.PUSH_GPRv_50_0
    spec_run [Read_GPR => readGPR64_run _ _ hmode,
      X86.Instructions.Operations.PUSH => hpush]

theorem push_r64_step_of_push [Bindings] [MemoryModel σ] (s : X86.State σ)
    (h : ReadyToStep s) (op : UInt8) (hop : PushOpcode op) (hcode : BytesAt s s.RIP [op])
    (hlow : s.RIP.toNat + 1 ≤ memoryLimit σ) (u : X86.State σ)
    (hpush : (X86.Instructions.Operations.PUSH 64
      ((Operand.reg (gprNumber (legacyContext s.DS).rex_b4 (legacyContext s.DS).rex_b3
        (op.toBitVec.extractLsb' 0 3)) : Operand 64).read (afterFetches (beforeFetch s) 2))).run
        (withNextIP (afterFetches (beforeFetch s) 2) (BitVec.add s.RIP 1#64)) = (.ok (), u))
    (hrep : u.Repeat_String_Operation = false) (hcs : u.CS = s.CS)
    (hlma : u.IA32_EFER.LMA = s.IA32_EFER.LMA) :
    X86.Machine.step s translation events = some (.next (finishStep u)) := by
  have hdecode := decodeLegacy0_run_of_push s h op hop hcode hlow
  have hmode : In64BitMode (afterFetches (beforeFetch s) 2) :=
    in64BitMode_of_flatCode64 h.cpu.cs h.cpu.efer.lma
  rw [push_r_form_of_push _ _ _ _ rfl rfl rfl hmode u hpush] at hdecode
  apply eq_of_finishDecoded (fun t : X86.State σ => some (StepResult.next (finishStep t)))
  · exact hrep
  exact step_none_legacy0 s _ h op [] hop.legacyOpcode hcode hlow hdecode
    (hmode.of_cs_lma_eq hcs hlma)

theorem push_r64_rex_step_of_push [Bindings] [MemoryModel σ] (s : X86.State σ)
    (h : ReadyToStep s) (rex op : UInt8) (hrex : RexPrefix rex.toBitVec)
    (hop : PushOpcode op) (hcode : BytesAt s s.RIP [rex, op])
    (hlow : s.RIP.toNat + 2 ≤ memoryLimit σ) (u : X86.State σ)
    (hpush : (X86.Instructions.Operations.PUSH 64
      ((Operand.reg (gprNumber (rexContext s.DS rex.toBitVec).rex_b4 (rexContext s.DS rex.toBitVec).rex_b3
        (op.toBitVec.extractLsb' 0 3)) : Operand 64).read (afterFetches (beforeFetch s) 3))).run
        (withNextIP (afterFetches (beforeFetch s) 3) (BitVec.add s.RIP 2#64)) = (.ok (), u))
    (hrep : u.Repeat_String_Operation = false) (hcs : u.CS = s.CS)
    (hlma : u.IA32_EFER.LMA = s.IA32_EFER.LMA) :
    X86.Machine.step s translation events = some (.next (finishStep u)) := by
  have hdecode := decodeLegacy0_run_of_rex_push s h rex op hop hcode hlow
  have hmode : In64BitMode (afterFetches (beforeFetch s) 3) :=
    in64BitMode_of_flatCode64 h.cpu.cs h.cpu.efer.lma
  rw [push_r_form_of_push _ _ _ _ rfl rfl rfl hmode u hpush] at hdecode
  apply eq_of_finishDecoded (fun t : X86.State σ => some (StepResult.next (finishStep t)))
  · exact hrep
  exact step_rex_legacy0 s _ h rex op [] hrex hop.legacyOpcode hcode hlow hdecode
    (hmode.of_cs_lma_eq hcs hlma)

end Step

irq_rule Kernel.Proofs.Direct.UserStepBus.push_r64_step_of_push
irq_rule Kernel.Proofs.Direct.UserStepBus.push_r64_rex_step_of_push

variable {live : JobChannel.Startup.Window.Present} {i : Fin 16}

private theorem push_r64_of_step [inst : Bindings] (s : BusCpu) (A : AddressSpace)
    (bytes : List UInt8) (r : BitVec 5) (hne : 0 < bytes.length) (hlen : bytes.length < 2^32)
    (run : letI := userFetchModel live i;
      IRQ.Armed s → BytesAt s s.RIP bytes →
      s.RIP.toNat + bytes.length ≤ @memoryLimit Uart.Bus _ (userLayout live i) →
      let t := withNextIP (afterFetches (beforeFetch s) (bytes.length + 1))
        (BitVec.add s.RIP (BitVec.ofNat 64 bytes.length))
      ∀ u : BusCpu,
        (X86.Instructions.Operations.PUSH 64 ((Operand.reg r : Operand 64).read s)).run t =
          (.ok (), u) →
        u.Repeat_String_Operation = false → u.CS = s.CS → u.IA32_EFER.LMA = s.IA32_EFER.LMA →
        X86.Machine.step s = some (.next (finishStep u))) :
    PushR64 live i s A bytes r := by
  letI := userFetchModel live i
  letI : MemoryLayout Uart.Bus := userLayout live i
  unfold PushR64
  intro ready backed stack cs hc slot v mapped cov
  let t₁ := withNextIP (afterFetches (beforeFetch s) (bytes.length + 1))
    (BitVec.add s.RIP (BitVec.ofNat 64 bytes.length))
  have fixed : fixedPart t₁ = fixedPart s := by
    simp only [t₁,withNextIP,fixedPart,afterFetches,beforeFetch,resetStepFields]
  have model : Ready inst live i s := ready.model
  have ht : UserState.Hardware inst i t₁ := model.hw.transfer fixed (Frame.refl _)
  obtain ⟨ph,hpush,span,cov'⟩ := pushOperation (A := A) ht model.window backed stack cs v
    mapped cov
  have step := run ready hc.bytesAt (hc.below hne hlen) _ hpush ready.ready.repeatClear rfl rfl
  obtain ⟨uart,status,stores⟩ := (span.confined v).logs t₁.external
  have fixed' : fixedPart (finishStep {UserAccess.afterPush t₁ (UserAccess.writes ph v) with
      GPR := UserAccess.pushRegs t₁ 64}) = fixedPart s := by
    simp only [finishStep,t₁,withNextIP,UserAccess.afterPush,stackAccess,fixedPart,afterFetches,
      beforeFetch,resetStepFields]
  refine ⟨_,step,fixed',quiet_of_fixedPart ready.ready fixed',?_,rfl,rfl,rfl,rfl,
    store_ram cov' v t₁.external,uart,status,_,stores,
    fun x hx => span.confined v x (List.mem_reverse.mp hx)⟩
  simp [finishStep,t₁,withNextIP,UserAccess.afterPush,stackAccess,afterFetches,beforeFetch,
    resetStepFields,ready.ready.repeatClear,ready.ready.msr]

theorem push_r64 [inst : Bindings] (s : BusCpu) (A : AddressSpace) (op : UInt8)
    (hop : PushOpcode op) :
    PushR64 live i s A [op] (gprNumber 0 0 (opcodeReg op)) := by
  letI := userFetchModel live i
  exact push_r64_of_step s A [op] _ (by simp) (by simp)
    (fun h => IRQ.Library.Kernel.Proofs.Direct.UserStepBus.push_r64_step_of_push s h op hop)

theorem push_r64_rex [inst : Bindings] (s : BusCpu) (A : AddressSpace) (rex op : UInt8)
    (hrex : RexPrefix rex.toBitVec) (hop : PushOpcode op) :
    PushR64 live i s A [rex, op] (gprNumber 0 (rexB rex.toBitVec) (opcodeReg op)) := by
  letI := userFetchModel live i
  exact push_r64_of_step s A [rex, op] _ (by simp) (by simp)
    (fun h => IRQ.Library.Kernel.Proofs.Direct.UserStepBus.push_r64_rex_step_of_push
      s h rex op hrex hop)

end Kernel.Proofs.Direct.UserStepBus
