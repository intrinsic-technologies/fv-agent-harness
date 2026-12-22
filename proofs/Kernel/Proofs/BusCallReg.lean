import Kernel.Proofs.BusCallStore

namespace Kernel.Proofs.Direct.UserStepBus
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Machine (AddressSpace)
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

section Decode
variable {σ : Type} [PhysicalMemory σ]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ]

omit events in
theorem call_r_form_of_call [Bindings] (t u : X86.State σ) (ip : Addr)
    (ctx : Instruction_Context) (rm : BitVec 3) (hmode64 : ctx.is_mode64 = true)
    (hlock : ctx.lock_prefix_present = false) (hmode : In64BitMode t)
    (run : ∀ c : Instruction_Context, (X86.Instructions.Operations.CALL_NEAR 64 c
      ((Operand.reg (gprNumber ctx.rex_b4 ctx.rex_b3 rm) : Operand 64).read t)
      false true c.no_track_prefix).run (withNextIP t ip) = (.ok (),u)) :
    (X86.Instructions.CALL_NEAR_GPRv ip ctx rm).run t = (.ok (),u) := by
  have hcontext : ({ ctx with is_mode64 := true, lock_prefix_present := false } :
      Instruction_Context) = ctx := by
    cases ctx
    simp_all
  rw [← hcontext]
  simp only [Operand.read_reg64] at run
  unfold X86.Instructions.CALL_NEAR_GPRv
  spec_run [Read_GPR => readGPR64_run _ _ hmode,
    X86.Instructions.Operations.CALL_NEAR => run _]

theorem call_r64_step_of_call [Bindings] [MemoryModel σ] (s : X86.State σ)
    (h : ReadyToStep s) (pre : List UInt8)
    (hpre : ∀ p ∈ pre, ScanPrefix p) (hlen : pre.length ≤ 8)
    (hrex2 : (scanContext s.DS (PrefixSegments.ofState s) pre).rex2_prefix_present = false)
    (hlock : (scanContext s.DS (PrefixSegments.ofState s) pre).lock_prefix_present = false)
    (hmode64 : (scanContext s.DS (PrefixSegments.ofState s) pre).is_mode64 = true)
    (modrm : UInt8) (hmod : modrmMod modrm = 3) (hreg : modrmReg modrm = 2)
    (hcode : BytesAt s s.RIP (pre ++ [0xFF, modrm]))
    (hlow : s.RIP.toNat + (pre.length + 2) ≤ memoryLimit σ) (u : X86.State σ)
    (run : ∀ c : Instruction_Context, (X86.Instructions.Operations.CALL_NEAR 64 c
      ((Operand.reg (gprNumber (scanContext s.DS (PrefixSegments.ofState s) pre).rex_b4
        (scanContext s.DS (PrefixSegments.ofState s) pre).rex_b3 (modrmRm modrm)) :
          Operand 64).read s) false true c.no_track_prefix).run
        (withNextIP (afterFetches (beforeFetch s) (pre.length + 3))
          (BitVec.add s.RIP (BitVec.ofNat 64 (pre.length + 2)))) = (.ok (),u))
    (hrep : u.Repeat_String_Operation = false) (hcs : u.CS = s.CS)
    (hlma : u.IA32_EFER.LMA = s.IA32_EFER.LMA) :
    X86.Machine.step s translation events = some (.next (finishStep u)) := by
  let ctx := scanContext s.DS (PrefixSegments.ofState s) pre
  have hlow' : s.RIP.toNat + (pre ++ [0xFF, modrm]).length ≤ memoryLimit σ := by
    simpa using hlow
  have hdecode := decodeLegacy0_run_of_FF_call_register s h _ pre.length modrm hmod hreg hcode hlow'
    (by simp) (by simp) (by omega) ctx hrex2
  have hmode : In64BitMode (afterFetches (beforeFetch s) (pre.length + 3)) :=
    in64BitMode_of_flatCode64 h.cpu.cs h.cpu.efer.lma
  rw [call_r_form_of_call _ u _ _ _ hmode64 hlock hmode run] at hdecode
  apply eq_of_finishDecoded (fun t : X86.State σ => some (StepResult.next (finishStep t)))
  · exact hrep
  exact step_scan_legacy0 s _ h pre 0xFF [modrm] hpre
    (legacyOpcode_of_check _ ⟨by decide,by decide⟩) (by omega) hcode hlow' hdecode
    (hmode.of_cs_lma_eq hcs hlma)

end Decode

irq_rule Kernel.Proofs.Direct.UserStepBus.call_r64_step_of_call

variable [inst : Bindings] {live : JobChannel.Startup.Window.Present} {i : Fin 16}

theorem call_r64 (s : BusCpu) (A : AddressSpace) (m : UInt8)
    (hmod : modrmMod m = 3) (hreg : modrmReg m = 2) :
    CallR64 live i s A [0xFF,m] (gprNumber 0 0 (modrmRm m)) := by
  letI := userFetchModel live i
  letI : MemoryLayout Uart.Bus := userLayout live i
  intro ready backed stack cs hc low mapped cov
  refine callStore (live := live) (i := i) s A false 2 _ ready backed stack cs low mapped cov ?_
  intro u ht called hrep hcs hlma
  exact IRQ.Library.Kernel.Proofs.Direct.UserStepBus.call_r64_step_of_call s ready []
    (by simp) (by simp) rfl rfl rfl m hmod hreg hc.bytesAt (hc.below (by simp) (by simp)) u
    (fun c => called.indirect ht.machine ht.cpl c c.no_track_prefix) hrep hcs hlma

theorem call_r64_rex (s : BusCpu) (A : AddressSpace) (rex m : UInt8)
    (hr : RexPrefix rex.toBitVec) (hmod : modrmMod m = 3) (hreg : modrmReg m = 2) :
    CallR64 live i s A [rex,0xFF,m] (gprNumber 0 (rexB rex.toBitVec) (modrmRm m)) := by
  letI := userFetchModel live i
  letI : MemoryLayout Uart.Bus := userLayout live i
  intro ready backed stack cs hc low mapped cov
  refine callStore (live := live) (i := i) s A false 3 _ ready backed stack cs low mapped cov ?_
  intro u ht called hrep hcs hlma
  refine IRQ.Library.Kernel.Proofs.Direct.UserStepBus.call_r64_step_of_call s ready [rex]
    (by simpa using hr.scanPrefix) (by simp)
    (by rw [scanContext_rex _ _ hr]; rfl) (by rw [scanContext_rex _ _ hr]; rfl)
    (by rw [scanContext_rex _ _ hr]; rfl) m hmod hreg hc.bytesAt (hc.below (by simp) (by simp))
    u ?_ hrep hcs hlma
  intro c
  rw [scanContext_rex _ _ hr]
  exact called.indirect ht.machine ht.cpl c c.no_track_prefix

end Kernel.Proofs.Direct.UserStepBus
