import Kernel.Proofs.ReadAluBase
import X86Proofs.Instructions.Cmp.Generated.M8R8.Triple

namespace Kernel.Proofs.Direct.UserStepBus.ReadAlu
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Machine (AddressSpace)
open X86.UserProcess (codeRange)
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

section Decode
variable {σ : Type} [PhysicalMemory σ]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ]

omit events in
theorem cmp_m8_r8_form_read [Bindings] {asz : Int}
    (s t : X86.State σ) (ip : BitVec 64)
    (ctx : Instruction_Context) (mod : BitVec 2) (reg rm : BitVec 3) (haddr : ctx.address_size = asz)
    (hlock : ctx.lock_prefix_present = false)
    (hreg : ctx.rex_prefix_present = true ∨ (gprNumber ctx.rex_r4 ctx.rex_r3 reg).toNat < 4)
    (off next addr : BitVec 64) (seg : Segment) (isRip : Bool) {baseUsesRsp : Bool}
    (hea : (Effective_Address asz ctx mod rm 1 ip).run s = (.ok (off, seg, next, isRip, baseUsesRsp), t))
    (hrip : Handle_RIP_Relative_Address asz isRip off next = .ok addr)
    (v : BitVec 8)
    (hread : (Logical_Mem_Read seg addr 8 .Memory_Read .Normal_Alignment false).run t =
      (.ok v, dataAccess t "load")) (hmode : In64BitMode t) :
    (X86.Instructions.CMP_MEMb_GPR8 ip ctx mod reg rm).run s =
      let src : Operand 8 := .reg (gprNumber ctx.rex_r4 ctx.rex_r3 reg)
      (.ok (), writeFlagsOutputs (dataAccess t "load")
        (cmpSpec
          v (src.read t)) 0 next) := by
  have hcontext : {ctx with address_size := asz, lock_prefix_present := false} = ctx := by
    cases ctx
    simp_all
  rw [← hcontext]
  unfold X86.Instructions.CMP_MEMb_GPR8
  simp only [writeFlagsOutputs, Operand.read, oracleSkip_zero]
  refine (specM_bind_run _ _ hea).trans ?_
  spec_bind_with (readGPR8_run_of_lowByte _ _ _ (lowByte_of_rex hreg) hmode)
  refine (specM_bind_run _ _ (s := t) (value := addr) (by rw [hrip]; rfl)).trans ?_
  spec_run [
    Logical_Mem_Read => hread,
    X86.Instructions.Operations.CMP => cmp_operation _ 8 (by decide) _ _]

theorem cmp_m8_r8_step_read [Bindings] [MemoryModel σ] (s : X86.State σ)
    (h : ReadyToStep s) (pre : List UInt8)
    (hpre : ∀ p ∈ pre, ScanPrefix p) (hlen : pre.length ≤ 8)
    (haddr : (scanContext s.DS (PrefixSegments.ofState s) pre).address_size = 64)
    (hrex2 : (scanContext s.DS (PrefixSegments.ofState s) pre).rex2_prefix_present = false)
    (hlock : (scanContext s.DS (PrefixSegments.ofState s) pre).lock_prefix_present = false)
    (reg : BitVec 3)
    (hreg : (scanContext s.DS (PrefixSegments.ofState s) pre).rex_prefix_present = true ∨
      (gprNumber (scanContext s.DS (PrefixSegments.ofState s) pre).rex_r4 (scanContext s.DS (PrefixSegments.ofState s) pre).rex_r3
        reg).toNat < 4) (am : AddrMode) (hv : am.Valid)
    (hctx : SegAddrContext (scanContext s.DS (PrefixSegments.ofState s) pre) am)
    (hcode : BytesAt s s.RIP (pre ++ 0x38 :: am.modrm reg :: am.tail))
    (hlow : s.RIP.toNat + (pre.length + 2 + am.tail.length) ≤ memoryLimit σ)
    (v : BitVec 8)
    (hread : let ctx := scanContext s.DS (PrefixSegments.ofState s) pre
      let t := afterFetches (beforeFetch s) (pre.length + 2 + am.tail.length + 1)
      (Logical_Mem_Read (effSegment ctx (if am.isStack = true then s.SS else s.DS))
        (am.addrAt s (pre.length + 2 + am.tail.length)) 8 .Memory_Read .Normal_Alignment false).run t =
      (.ok v, dataAccess t "load")) :
    let ctx := scanContext s.DS (PrefixSegments.ofState s) pre
    let src : Operand 8 := .reg (gprNumber ctx.rex_r4 ctx.rex_r3 reg)
    X86.Machine.step s translation events = some (.next (afterStep s (pre.length + 2 + am.tail.length) fun t =>
      writeFlagsOutputs (dataAccess t "load")
        (cmpSpec
          v (src.read t)) 0
        (BitVec.add s.RIP (BitVec.ofNat 64 (pre.length + 2 + am.tail.length))))) := by
  intro ctx src
  have hlen' : (pre ++ 0x38 :: am.modrm reg :: am.tail).length =
      pre.length + 2 + am.tail.length := by simp; omega
  have hlow' : s.RIP.toNat + (pre ++ 0x38 :: am.modrm reg :: am.tail).length ≤ memoryLimit σ := by
    rw [hlen']; exact hlow
  have h5 := am.tail_length_le
  have hdecode := decodeLegacy0_run_of_38_memory s h _ pre.length (am.modrm reg)
    (by rw [AddrMode.modrmMod_modrm]; exact am.mod_ne_three) hcode hlow' (getElem?_pre_op _ _ _ _)
    (getElem?_pre_modrm _ _ _ _) (by omega) ctx hrex2
  simp only [AddrMode.modrmMod_modrm, AddrMode.modrmReg_modrm, AddrMode.modrmRm_modrm] at hdecode
  have hea := memAlu_ea_seg_data s h pre 0x38 reg am hv [] ctx hctx (by simpa using hcode)
    (by simpa using hlow') (by omega)
  rw [show pre.length + 3 + am.tail.length = pre.length + 2 + am.tail.length + 1 by omega] at hea
  let t := afterFetches (beforeFetch s) (pre.length + 2 + am.tail.length + 1)
  have hmode : In64BitMode t := in64BitMode_of_flatCode64 h.cpu.cs h.cpu.efer.lma
  have hrip := handleRIPRelativeAddress_addrMode_run am (beforeFetch s)
    (BitVec.add s.RIP (BitVec.ofNat 64 (pre.length + 2 + am.tail.length)))
  rw [AddrMode.addr_of_gpr rfl] at hrip
  rw [cmp_m8_r8_form_read _ t _ _ _ _ _ haddr hlock hreg _ _ _ _ _ hea hrip v hread hmode]
    at hdecode
  apply eq_of_finishDecoded (fun t : X86.State σ => some (StepResult.next (finishStep t)))
  · exact h.ready.repeatClear
  exact step_scan_legacy0 s _ h pre 0x38 _ hpre (legacyOpcode_of_check _ ⟨by decide, by decide⟩)
    (by omega) hcode hlow' hdecode (hmode.of_cs_lma_eq rfl rfl)

end Decode

irq_rule Kernel.Proofs.Direct.UserStepBus.ReadAlu.cmp_m8_r8_step_read

variable {live : JobChannel.Startup.Window.Present} {i : Fin 16}

theorem cmp_m8_r8_rex [inst : Bindings] (s : BusCpu) (A : AddressSpace)
    (rex : UInt8) (hr : RexPrefix rex.toBitVec) (reg : BitVec 3) (am : AddrMode)
    (hv : am.Valid) (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) :
    Run live i s A am (3 + am.tail.length) 1
      (rex :: 0x38 :: am.modrm reg :: am.tail)
      (cmpMREffect s.RIP (3 + am.tail.length) 8 (gprNumber 0 (rexR rex.toBitVec) reg) am (viewOf A s)) := by
  letI := userFetchModel live i
  letI : MemoryLayout Uart.Bus := userLayout live i
  intro h backed sc sm ss hcode lin mapped cov
  have hread := read (inst := inst) (live := live) (i := i) (s := s) (A := A)
    (am := am) (len := (3 + am.tail.length)) (n := 8) (by unfold UserAccess.Width; decide)
    h backed sc sm ss mapped cov
  have hlow : s.RIP.toNat + (3 + am.tail.length) ≤ memoryLimit Uart.Bus := by
    have := am.tail_length_le
    have := hcode.below (by simp) (by simp; omega)
    simp only [List.length_cons] at this
    omega
  have hstep := IRQ.Library.Kernel.Proofs.Direct.UserStepBus.ReadAlu.cmp_m8_r8_step_read
    s h [rex] (by simpa using hr.scanPrefix) (by simp)
    (by rw [scanContext_rex _ _ hr]; rfl) (by rw [scanContext_rex _ _ hr]; rfl)
    (by rw [scanContext_rex _ _ hr]; rfl) reg
    (.inl (by rw [scanContext_rex _ _ hr]; rfl)) am hv
    (by rw [scanContext_rex _ _ hr]; exact (AddrContext.rex _ _ am hx hb).toSeg)
    hcode.bytesAt hlow (memLoad (viewOf A s).external lin 8)
      (by rw [scanContext_rex _ _ hr]; exact hread)
  simp only [scanContext_rex _ _ hr] at hstep
  refine ⟨_, hstep, armed_of_fixedPart h (fixedPart_afterStep_loadFlags _ _ _ _ _) rfl,
    ⟨IRQ.Library.X86Proofs.afterStep_loadWriteFlagsOutputs_rip h _ _ _ _, trivial, StatusFlagsOutcome.allows_store ?_ _,
      AgreesExcept.afterStep_loadWriteFlagsOutputs s _ _ _ _⟩⟩
  · exact StatusFlagsOutcome.allows_ofStatusFlags _

end Kernel.Proofs.Direct.UserStepBus.ReadAlu
