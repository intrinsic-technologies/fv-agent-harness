import Kernel.Proofs.MulForm

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

namespace Kernel.Proofs.Direct.UserStepBus
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open scoped X86.Machine.Hardware

section Decode
variable {σ : Type} [PhysicalMemory σ]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ]

omit events in
theorem imul_form_of_read [Bindings] {asz : Int} (s t u : X86.State σ) (ip : BitVec 64)
    (ctx : Instruction_Context) (mod : BitVec 2) (reg rm : BitVec 3)
    (hsize : ctx.operand_size = 64) (haddr : ctx.address_size = asz)
    (hlock : ctx.lock_prefix_present = false)
    (off next addr : BitVec 64) (seg : Segment) (isRip : Bool) {baseUsesRsp : Bool}
    (imm : BitVec 32)
    (hea : (Effective_Address asz ctx mod rm 1 ip).run s =
      (.ok (off, seg, next, isRip, baseUsesRsp), t))
    (hfetch : (Mem_Fetch next 32).run t = (.ok imm, u))
    (hrip : Handle_RIP_Relative_Address asz isRip off (BitVec.add next 4#64) = .ok addr)
    (hmode : In64BitMode u) (v : BitVec 64)
    (hread : (Logical_Mem_Read seg addr 64 .Memory_Read .Normal_Alignment false).run u =
      (.ok v, dataAccess u "load")) :
    (X86.Instructions.IMUL_GPRv_MEMv_IMMz ip ctx mod reg rm).run s =
      let dst : Operand 64 := .reg (gprNumber ctx.rex_r4 ctx.rex_r3 reg)
      let z := dataAccess u "load"
      (.ok (), writeOutputs z dst
        (imulSpec (fun i => oracleBit (oracleSkip z.oracle i)) v (imm.signExtend 64)) 4
        (BitVec.add next 4#64)) := by
  have hcontext :
      {ctx with operand_size := 64, address_size := asz, lock_prefix_present := false} = ctx := by
    cases ctx
    simp_all
  rw [← hcontext]
  unfold X86.Instructions.IMUL_GPRv_MEMv_IMMz
  simp only [writeOutputs, Operand.write_reg64]
  refine (specM_bind_run _ _ hea).trans ?_
  spec_bind_with hfetch
  spec_bind_rfl
  spec_bind_rfl
  spec_bind_rfl
  refine (specM_bind_run _ _ (s := u) (value := addr) (by
    show (liftM (Handle_RIP_Relative_Address asz isRip off (BitVec.add next 4#64)) :
      X86.Runtime.SpecM X86.Exception (X86.State σ) (BitVec 64)).run u = _
    rw [hrip]; rfl)).trans ?_
  spec_run [
    Logical_Mem_Read => hread,
    X86.Instructions.Operations.IMUL_SINGLE => imul_operation _ 64 (by decide) _ _,
    Write_GPR => writeGPR64_run _ _ _ (hmode.of_cs_lma_eq rfl rfl)]

theorem imul_step_of_read [Bindings] [MemoryModel σ] (s : X86.State σ)
    (h : ReadyToStep s) (rex : UInt8) (hrex : RexWPrefix rex.toBitVec)
    (reg : BitVec 3) (am : AddrMode) (hv : am.Valid) (hx : rexX rex.toBitVec = am.rexX)
    (hb : rexB rex.toBitVec = am.rexB) (imm : BitVec 32)
    (hcode : BytesAt s s.RIP (rex :: 0x69 :: am.modrm reg :: (am.tail ++ immBytes 32 imm)))
    (hlow : s.RIP.toNat + (7 + am.tail.length) ≤ memoryLimit σ) (v : BitVec 64)
    (hread : (Logical_Mem_Read (nullDataSegment (if am.isStack = true then s.SS else s.DS))
        (am.addrAt s (7 + am.tail.length)) 64 .Memory_Read .Normal_Alignment false).run
        (afterFetches (beforeFetch s) (7 + am.tail.length + 1)) =
      (.ok v, dataAccess (afterFetches (beforeFetch s) (7 + am.tail.length + 1)) "load")) :
    let dst : Operand 64 := .reg (gprNumber 0 (rexR rex.toBitVec) reg)
    X86.Machine.step s translation events = some (.next (afterStep s (7 + am.tail.length) fun t =>
      let z := dataAccess t "load"
      writeOutputs z dst (imulSpec (fun i => oracleBit (oracleSkip z.oracle i)) v
        (imm.signExtend 64)) 4 (BitVec.add s.RIP (BitVec.ofNat 64 (7 + am.tail.length))))) := by
  intro dst
  let pre := [rex]
  let bytes := pre ++ 0x69 :: am.modrm reg :: (am.tail ++ immBytes 32 imm)
  have hlen : bytes.length = 7 + am.tail.length := by simp [bytes, pre]; omega
  have hlow' : s.RIP.toNat + bytes.length ≤ memoryLimit σ := by rw [hlen]; exact hlow
  have h5 := am.tail_length_le
  have hmode (k : Nat) : In64BitMode (afterFetches (beforeFetch s) k) :=
    in64BitMode_of_flatCode64 h.cpu.cs h.cpu.efer.lma
  let ctx := rexContext s.DS rex.toBitVec
  have hdecode := decodeLegacy0_run_of_69_memory s h bytes 1 (am.modrm reg)
    (by rw [AddrMode.modrmMod_modrm]; exact am.mod_ne_three) hcode hlow'
    (getElem?_pre_op pre _ _ _) (getElem?_pre_modrm pre _ _ _) (by decide) ctx rfl
  simp only [AddrMode.modrmMod_modrm, AddrMode.modrmReg_modrm, AddrMode.modrmRm_modrm] at hdecode
  have hea := memAlu_ea_seg_data s h pre 0x69 reg am hv (immBytes 32 imm) ctx
    (AddrContext.rex _ _ am hx hb).toSeg hcode hlow' (by simp [pre]; omega)
  have hc : BytesAt (beforeFetch s) (beforeFetch s).RIP bytes := hcode
  have hfetch := memFetch_run_of_bytesAt_imm (beforeFetch s) (4 + am.tail.length)
    h.fetchReady hc hlow' 32 (by decide) imm (3 + am.tail.length)
    (getElem?_pre_imm pre 0x69 (am.modrm reg) am.tail imm) (by rw [hlen]; omega) (by omega)
  rw [show 4 + am.tail.length + 32 / 8 = 7 + am.tail.length + 1 by omega] at hfetch
  have hrip := handleRIPRelativeAddress_addrMode_run am (beforeFetch s)
    (BitVec.add s.RIP (BitVec.ofNat 64 (7 + am.tail.length)))
  rw [AddrMode.addr_of_gpr rfl] at hrip
  have hrip' : Handle_RIP_Relative_Address 64 am.isRip (am.offset (beforeFetch s))
      (BitVec.add (BitVec.add s.RIP (BitVec.ofNat 64 (3 + am.tail.length))) 4#64) =
        .ok (am.addrAt s (7 + am.tail.length)) := by
    rw [add_ofNat_add, show 3 + am.tail.length + 4 = 7 + am.tail.length by omega]
    exact hrip
  change (Effective_Address 64 ctx am.mod am.rm 1 (BitVec.add s.RIP 3#64)).run
      (afterFetches (beforeFetch s) 4) =
    (.ok (am.offset (beforeFetch s), nullDataSegment (if am.isStack = true then s.SS else s.DS),
      BitVec.add s.RIP (BitVec.ofNat 64 (3 + am.tail.length)), am.isRip, am.baseUsesRsp),
      afterFetches (beforeFetch s) (4 + am.tail.length)) at hea
  rw [imul_form_of_read _ _ _ _ _ _ _ _ (hrex.operand_size s.DS) rfl rfl _ _ _ _ _ _
    hea hfetch hrip' (hmode _) v hread, add_ofNat_add,
    show 3 + am.tail.length + 4 = 7 + am.tail.length by omega] at hdecode
  apply eq_of_finishDecoded (fun t : X86.State σ => some (StepResult.next (finishStep t)))
  · exact h.ready.repeatClear
  exact step_rex_legacy0 s _ h rex 0x69 _ hrex.rexPrefix
    (legacyOpcode_of_check _ ⟨by decide, by decide⟩) hcode hlow' hdecode
    ((hmode (7 + am.tail.length + 1)).of_cs_lma_eq rfl rfl)

end Decode

irq_rule Kernel.Proofs.Direct.UserStepBus.imul_step_of_read

theorem imul_r64_m64_imm32 : ImulLoadImm := by
  intro live i inst s A rex hrex reg am hv hx hb imm
  letI := userFetchModel live i
  letI : MemoryLayout Uart.Bus := userLayout live i
  intro ready backed sc sm ss hc lin mapped cov
  have hlow : s.RIP.toNat + (7 + am.tail.length) ≤ memoryLimit Uart.Bus := by
    have := am.tail_length_le
    have := hc.below (by simp) (by simp; omega)
    simp only [List.length_cons, List.length_append, immBytes_length] at this
    omega
  let t := afterFetches (beforeFetch s) (7 + am.tail.length + 1)
  have fixed : fixedPart t = fixedPart s := by
    simp only [t,fixedPart,afterFetches,beforeFetch,resetStepFields]
  have model : Ready inst live i s := ready.model
  have ht : UserState.Hardware inst i t := model.hw.transfer fixed (Frame.refl _)
  have hi : lin.toNat + 8 ≤ 2^47 := by
    have h7 : lin.toNat + 7 < 2^32 + 2^26 := (mapped 7 (by decide)).2.1
    omega
  let seg := nullDataSegment (if am.isStack = true then s.SS else s.DS)
  have hs : UserAccess.SegmentOK seg lin lin := UserAccess.nullSegment _ sc sm ss lin
  have w : UserAccess.Width 64 := .inr (.inr (.inr (.inl rfl)))
  have lr : UserAccess.linearResult (UserAccess.logical t seg lin 64) lin .Normal_Alignment =
      .ok (UserAccess.linearize (UserAccess.logical t seg lin 64) lin) :=
    linear_normal _ _ (k := 8) rfl (endpoints_low hi (by decide))
  have hread := logicalReadAny (A := A) ht model.window backed hs w .Normal_Alignment lr
    mapped cov
  have step := IRQ.Library.Kernel.Proofs.Direct.UserStepBus.imul_step_of_read s ready rex
    hrex reg am hv hx hb imm hc.bytesAt hlow _ hread
  refine ⟨_,step,armed_of_fixedPart ready (fixedPart_afterStep_loadWriteOutputs _ _ _ _ _ _) rfl,
    ?_,?_,StatusFlagsOutcome.allows_store ?_ _,AgreesExcept.afterStep_loadWriteOutputs s _ _ _ _ _⟩
  · simp [afterStep, finishStep, writeOutputs, Operand.write, setFlags, dataAccess, afterFetches,
      beforeFetch, resetStepFields, ready.ready.repeatClear, ready.ready.msr]
    try rfl
  · show Operand.read _ _ = _
    rw [Operand.read_afterStep]
    simp only [Operand.read_writeOutputs_self, imulSpec]
    rfl
  · exact imulFlags_allows _ _ _

end Kernel.Proofs.Direct.UserStepBus
