import Kernel.Proofs.UserStepBusPopForm

namespace Kernel.Proofs.Direct.UserStepBus
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Machine (AddressSpace)
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

def popInto {σ : Type} [PhysicalMemory σ] (t : X86.State σ) (r : BitVec 5) (v : BitVec 64) :
    X86.State σ :=
  (Operand.reg r : Operand 64).write
    ((Operand.reg 4 : Operand 64).write (dataAccess t "load") (stackPtr t + BitVec.ofNat 64 8)) v

section Step
variable {σ : Type} [PhysicalMemory σ]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ]

omit events in
theorem pop_r_form_of_pop [Bindings] (t : X86.State σ) (ip : BitVec 64)
    (ctx : Instruction_Context) (opcode : BitVec 8)
    (hmode64 : ctx.is_mode64 = true) (hosz : ctx.osz_prefix_present = false)
    (hlock : ctx.lock_prefix_present = false) (hmode : In64BitMode t) (v : BitVec 64)
    (hpop : (X86.Instructions.Operations.POP 64).run (withNextIP t ip) =
      (.ok (v,stackPtr (withNextIP t ip) + BitVec.ofNat 64 8),
        dataAccess (withNextIP t ip) "load")) :
    (X86.Instructions.POP_GPRv_58_0 ip ctx opcode).run t =
      (.ok (), popInto (withNextIP t ip)
        (gprNumber ctx.rex_b4 ctx.rex_b3 (opcode.extractLsb' 0 3)) v) := by
  simp only [popInto, Operand.write_reg64]
  have hw1 : ∀ w : BitVec 1, w = 0 ∨ w = 1 := by decide
  have hcontext : ({ ctx with
      is_mode64 := true, osz_prefix_present := false, lock_prefix_present := false,
      rex_w := ctx.rex_w } : Instruction_Context) = ctx := by
    cases ctx
    simp_all
  rw [← hcontext]
  generalize ctx.rex_w = w
  rcases hw1 w with rfl | rfl <;>
  · unfold X86.Instructions.POP_GPRv_58_0
    spec_run [X86.Instructions.Operations.POP => hpop, Write_RSP => writeRSP64_run _ _]
    refine (writeGPR64_run _ _ _ ?_).trans ?_
    · exact hmode.of_cs_lma_eq rfl rfl
    · simp only [Operand.write_reg64]
      rfl

theorem pop_r64_step_of_pop [Bindings] [MemoryModel σ] (s : X86.State σ)
    (h : ReadyToStep s) (op : UInt8) (hop : PopOpcode op) (hcode : BytesAt s s.RIP [op])
    (hlow : s.RIP.toNat + 1 ≤ memoryLimit σ) (v : BitVec 64)
    (hpop : (X86.Instructions.Operations.POP 64).run
        (withNextIP (afterFetches (beforeFetch s) 2) (BitVec.add s.RIP 1#64)) =
      (.ok (v,stackPtr (withNextIP (afterFetches (beforeFetch s) 2) (BitVec.add s.RIP 1#64)) +
        BitVec.ofNat 64 8),
        dataAccess (withNextIP (afterFetches (beforeFetch s) 2) (BitVec.add s.RIP 1#64)) "load")) :
    X86.Machine.step s translation events = some (.next (afterStep s 1 fun t =>
      popInto (withNextIP t (BitVec.add s.RIP 1#64))
        (gprNumber (legacyContext s.DS).rex_b4 (legacyContext s.DS).rex_b3
          (op.toBitVec.extractLsb' 0 3)) v)) := by
  have hdecode := decodeLegacy0_run_of_pop s h op hop hcode hlow
  have hmode : In64BitMode (afterFetches (beforeFetch s) 2) :=
    in64BitMode_of_flatCode64 h.cpu.cs h.cpu.efer.lma
  rw [pop_r_form_of_pop _ _ _ _ rfl rfl rfl hmode v hpop] at hdecode
  apply eq_of_finishDecoded (fun t : X86.State σ => some (StepResult.next (finishStep t)))
  · exact h.ready.repeatClear
  exact step_none_legacy0 s _ h op [] hop.legacyOpcode hcode hlow hdecode (hmode.of_cs_lma_eq rfl rfl)

theorem pop_r64_rex_step_of_pop [Bindings] [MemoryModel σ] (s : X86.State σ)
    (h : ReadyToStep s) (rex op : UInt8) (hrex : RexPrefix rex.toBitVec)
    (hop : PopOpcode op) (hcode : BytesAt s s.RIP [rex, op])
    (hlow : s.RIP.toNat + 2 ≤ memoryLimit σ) (v : BitVec 64)
    (hpop : (X86.Instructions.Operations.POP 64).run
        (withNextIP (afterFetches (beforeFetch s) 3) (BitVec.add s.RIP 2#64)) =
      (.ok (v,stackPtr (withNextIP (afterFetches (beforeFetch s) 3) (BitVec.add s.RIP 2#64)) +
        BitVec.ofNat 64 8),
        dataAccess (withNextIP (afterFetches (beforeFetch s) 3) (BitVec.add s.RIP 2#64)) "load")) :
    X86.Machine.step s translation events = some (.next (afterStep s 2 fun t =>
      popInto (withNextIP t (BitVec.add s.RIP 2#64))
        (gprNumber (rexContext s.DS rex.toBitVec).rex_b4 (rexContext s.DS rex.toBitVec).rex_b3
          (op.toBitVec.extractLsb' 0 3)) v)) := by
  have hdecode := decodeLegacy0_run_of_rex_pop s h rex op hop hcode hlow
  have hmode : In64BitMode (afterFetches (beforeFetch s) 3) :=
    in64BitMode_of_flatCode64 h.cpu.cs h.cpu.efer.lma
  rw [pop_r_form_of_pop _ _ _ _ rfl rfl rfl hmode v hpop] at hdecode
  apply eq_of_finishDecoded (fun t : X86.State σ => some (StepResult.next (finishStep t)))
  · exact h.ready.repeatClear
  exact step_rex_legacy0 s _ h rex op [] hrex hop.legacyOpcode hcode hlow hdecode
    (hmode.of_cs_lma_eq rfl rfl)

end Step

irq_rule Kernel.Proofs.Direct.UserStepBus.pop_r64_step_of_pop
irq_rule Kernel.Proofs.Direct.UserStepBus.pop_r64_rex_step_of_pop

variable {live : JobChannel.Startup.Window.Present} {i : Fin 16}

private theorem pop_r64_of_step [inst : Bindings] (s : BusCpu) (A : AddressSpace)
    (bytes : List UInt8) (r : BitVec 5) (hne : 0 < bytes.length) (hlen : bytes.length < 2^32)
    (run : letI := userFetchModel live i;
      IRQ.Armed s → BytesAt s s.RIP bytes →
      s.RIP.toNat + bytes.length ≤ @memoryLimit Uart.Bus _ (userLayout live i) →
      let t := withNextIP (afterFetches (beforeFetch s) (bytes.length + 1))
        (BitVec.add s.RIP (BitVec.ofNat 64 bytes.length))
      ∀ v : BitVec 64,
        (X86.Instructions.Operations.POP 64).run t =
          (.ok (v,stackPtr t + BitVec.ofNat 64 8),dataAccess t "load") →
        X86.Machine.step s = some (.next (finishStep (popInto t r v)))) :
    PopR64 live i s A bytes r := by
  letI := userFetchModel live i
  letI : MemoryLayout Uart.Bus := userLayout live i
  unfold PopR64
  intro ready backed stack code data hc mapped cov v
  let t₁ := withNextIP (afterFetches (beforeFetch s) (bytes.length + 1))
    (BitVec.add s.RIP (BitVec.ofNat 64 bytes.length))
  have fixed : fixedPart t₁ = fixedPart s := by
    simp only [t₁,withNextIP,fixedPart,afterFetches,beforeFetch,resetStepFields]
  have model : Ready inst live i s := ready.model
  have ht : UserState.Hardware inst i t₁ := model.hw.transfer fixed (Frame.refl _)
  have hpop := popOperation (A := A) ht model.window backed stack code data mapped cov
  have step := run ready hc.bytesAt (hc.below hne hlen) v hpop
  have fixed' : fixedPart (finishStep (popInto t₁ r v)) = fixedPart s := by
    simp only [t₁,finishStep,popInto,Operand.write_reg64,withNextIP,dataAccess,fixedPart,
      afterFetches,beforeFetch,resetStepFields]
  refine ⟨_,step,armed_of_fixedPart ready fixed' rfl,fixed',?_,rfl,rfl,rfl,rfl,rfl⟩
  simp [finishStep,popInto,Operand.write_reg64,withNextIP,dataAccess,afterFetches,
    beforeFetch,resetStepFields,ready.ready.repeatClear,ready.ready.msr]

theorem pop_r64 [inst : Bindings] (s : BusCpu) (A : AddressSpace) (op : UInt8)
    (hop : PopOpcode op) :
    PopR64 live i s A [op] (gprNumber 0 0 (opcodeReg op)) := by
  letI := userFetchModel live i
  exact pop_r64_of_step s A [op] _ (by simp) (by simp)
    (fun h => IRQ.Library.Kernel.Proofs.Direct.UserStepBus.pop_r64_step_of_pop s h op hop)

theorem pop_r64_rex [inst : Bindings] (s : BusCpu) (A : AddressSpace) (rex op : UInt8)
    (hrex : RexPrefix rex.toBitVec) (hop : PopOpcode op) :
    PopR64 live i s A [rex, op] (gprNumber 0 (rexB rex.toBitVec) (opcodeReg op)) := by
  letI := userFetchModel live i
  exact pop_r64_of_step s A [rex, op] _ (by simp) (by simp)
    (fun h => IRQ.Library.Kernel.Proofs.Direct.UserStepBus.pop_r64_rex_step_of_pop
      s h rex op hrex hop)

end Kernel.Proofs.Direct.UserStepBus
