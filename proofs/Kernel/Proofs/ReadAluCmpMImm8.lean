import Kernel.Proofs.ReadAluBase
import X86Proofs.Instructions.Cmp.Generated.MImm8.Triple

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
theorem cmp_m16_imm8_form_read [Bindings] {asz : Int}
    (s t u : X86.State σ) (ip : BitVec 64)
    (ctx : Instruction_Context) (mod : BitVec 2) (rm : BitVec 3)
    (hsize : ctx.operand_size = 16) (haddr : ctx.address_size = asz)
    (hlock : ctx.lock_prefix_present = false)
    (off next addr : BitVec 64) (seg : Segment) (isRip : Bool) {baseUsesRsp : Bool} (imm : BitVec 8)
    (hea : (Effective_Address asz ctx mod rm 1 ip).run s = (.ok (off, seg, next, isRip, baseUsesRsp), t))
    (hfetch : (Mem_Fetch next 8).run t = (.ok imm, u))
    (hrip : Handle_RIP_Relative_Address asz isRip off (BitVec.add next 1#64) = .ok addr)
    (v : BitVec 16)
    (hread : (Logical_Mem_Read seg addr 16 .Memory_Read .Normal_Alignment false).run u =
      (.ok v, dataAccess u "load")) :
    (X86.Instructions.CMP_MEMv_IMMb ip ctx mod rm).run s =
      (.ok (), writeFlagsOutputs (dataAccess u "load")
        (cmpSpec
          v (imm.signExtend 16)) 0
        (BitVec.add next 1#64)) := by
  have hcontext : {ctx with operand_size := 16, address_size := asz, lock_prefix_present := false} = ctx := by
    cases ctx
    simp_all
  rw [← hcontext]
  unfold X86.Instructions.CMP_MEMv_IMMb
  simp only [writeFlagsOutputs, oracleSkip_zero]
  refine (specM_bind_run _ _ hea).trans ?_
  spec_bind_with hfetch
  spec_bind_rfl
  spec_bind_rfl
  refine (specM_bind_run _ _ (s := u) (value := addr) (by
    show (liftM (Handle_RIP_Relative_Address asz isRip off (BitVec.add next 1#64)) :
      X86.Runtime.SpecM X86.Exception (X86.State σ) (BitVec 64)).run u = _
    rw [hrip]; rfl)).trans ?_
  spec_run [
    Logical_Mem_Read => hread,
    X86.Instructions.Operations.CMP => cmp_operation _ 16 (by decide) _ _]

theorem cmp_m16_imm8_step_read [Bindings] [MemoryModel σ] (s : X86.State σ)
    (h : ReadyToStep s) (pre : List UInt8)
    (hpre : ∀ p ∈ pre, ScanPrefix p) (hlen : pre.length ≤ 7)
    (hsize : (scanContext s.DS (PrefixSegments.ofState s) pre).operand_size = 16)
    (haddr : (scanContext s.DS (PrefixSegments.ofState s) pre).address_size = 64)
    (hrex2 : (scanContext s.DS (PrefixSegments.ofState s) pre).rex2_prefix_present = false)
    (hlock : (scanContext s.DS (PrefixSegments.ofState s) pre).lock_prefix_present = false)
    (am : AddrMode) (hv : am.Valid) (hctx : SegAddrContext (scanContext s.DS (PrefixSegments.ofState s) pre) am)
    (imm : BitVec 8)
    (hcode : BytesAt s s.RIP (pre ++ 0x83 :: am.modrm 7 :: (am.tail ++ immBytes 8 imm)))
    (hlow : s.RIP.toNat + (pre.length + 3 + am.tail.length) ≤ memoryLimit σ)
    (v : BitVec 16)
    (hread : let ctx := scanContext s.DS (PrefixSegments.ofState s) pre
      let t := afterFetches (beforeFetch s) (pre.length + 3 + am.tail.length + 1)
      (Logical_Mem_Read (effSegment ctx (if am.isStack = true then s.SS else s.DS))
        (am.addrAt s (pre.length + 3 + am.tail.length)) 16 .Memory_Read .Normal_Alignment false).run t =
      (.ok v, dataAccess t "load")) :
    X86.Machine.step s translation events = some (.next (afterStep s (pre.length + 3 + am.tail.length) fun t =>
      writeFlagsOutputs (dataAccess t "load")
        (cmpSpec
          v (imm.signExtend 16)) 0
        (BitVec.add s.RIP (BitVec.ofNat 64 (pre.length + 3 + am.tail.length))))) := by
  have hlen' : (pre ++ 0x83 :: am.modrm 7 :: (am.tail ++ immBytes 8 imm)).length =
      pre.length + 3 + am.tail.length := by simp; omega
  have hlow' : s.RIP.toNat + (pre ++ 0x83 :: am.modrm 7 :: (am.tail ++ immBytes 8 imm)).length ≤ memoryLimit σ := by
    rw [hlen']; exact hlow
  have h5 := am.tail_length_le
  have hdecode := decodeLegacy0_run_of_83_r7_memory s h _ pre.length (am.modrm 7)
    (by rw [AddrMode.modrmMod_modrm]; exact am.mod_ne_three) (AddrMode.modrmReg_modrm _ _) hcode hlow'
    (getElem?_pre_op _ _ _ _) (getElem?_pre_modrm _ _ _ _) (by omega) _ hrex2
  simp only [AddrMode.modrmMod_modrm, AddrMode.modrmRm_modrm] at hdecode
  have hea := memAlu_ea_seg_data s h pre 0x83 7 am hv (immBytes 8 imm) _ hctx hcode hlow' (by omega)
  have hc : BytesAt (beforeFetch s) (beforeFetch s).RIP
      (pre ++ 0x83 :: am.modrm 7 :: (am.tail ++ immBytes 8 imm)) := hcode
  have hfetch := memFetch_run_of_bytesAt_imm (beforeFetch s) (pre.length + 3 + am.tail.length)
    h.fetchReady hc hlow' 8 (by decide) imm (pre.length + 2 + am.tail.length)
    (getElem?_pre_imm pre 0x83 (am.modrm 7) am.tail imm) (by rw [hlen']; omega) (by omega)
  have hrip := handleRIPRelativeAddress_addrMode_run am (beforeFetch s)
    (BitVec.add s.RIP (BitVec.ofNat 64 (pre.length + 3 + am.tail.length)))
  rw [AddrMode.addr_of_gpr rfl] at hrip
  have hrip' : Handle_RIP_Relative_Address 64 am.isRip (am.offset (beforeFetch s))
      (BitVec.add (BitVec.add s.RIP (BitVec.ofNat 64 (pre.length + 2 + am.tail.length))) 1#64) =
        .ok (am.addrAt s (pre.length + 3 + am.tail.length)) := by
    rw [add_ofNat_add, show pre.length + 2 + am.tail.length + 1 = pre.length + 3 + am.tail.length by
      omega]
    exact hrip
  rw [cmp_m16_imm8_form_read _ _ _ _ _ _ _ hsize haddr hlock _ _ _ _ _ _ hea hfetch hrip' v hread,
    add_ofNat_add,
    show pre.length + 2 + am.tail.length + 1 = pre.length + 3 + am.tail.length by omega,
    show pre.length + 3 + am.tail.length + 8 / 8 = pre.length + 3 + am.tail.length + 1 by omega]
    at hdecode
  have hmode : In64BitMode (afterFetches (beforeFetch s) (pre.length + 3 + am.tail.length + 1)) :=
    in64BitMode_of_flatCode64 h.cpu.cs h.cpu.efer.lma
  apply eq_of_finishDecoded (fun t : X86.State σ => some (StepResult.next (finishStep t)))
  · exact h.ready.repeatClear
  exact step_scan_legacy0 s _ h pre 0x83 _ hpre (legacyOpcode_of_check _ ⟨by decide, by decide⟩)
    (by omega) hcode hlow' hdecode (hmode.of_cs_lma_eq rfl rfl)

omit events in
theorem cmp_m_imm8_form_read [Bindings] {asz : Int}
    (s t u : X86.State σ) (ip : BitVec 64)
    (ctx : Instruction_Context) (mod : BitVec 2) (rm : BitVec 3) (n : Nat) (hn : n = 64 ∨ n = 32)
    (hsize : ctx.operand_size = n) (haddr : ctx.address_size = asz)
    (hlock : ctx.lock_prefix_present = false)
    (off next addr : BitVec 64) (seg : Segment) (isRip : Bool) {baseUsesRsp : Bool} (imm : BitVec 8)
    (hea : (Effective_Address asz ctx mod rm 1 ip).run s = (.ok (off, seg, next, isRip, baseUsesRsp), t))
    (hfetch : (Mem_Fetch next 8).run t = (.ok imm, u))
    (hrip : Handle_RIP_Relative_Address asz isRip off (BitVec.add next 1#64) = .ok addr)
    (v : BitVec n)
    (hread : (Logical_Mem_Read seg addr n .Memory_Read .Normal_Alignment false).run u =
      (.ok v, dataAccess u "load")) :
    (X86.Instructions.CMP_MEMv_IMMb ip ctx mod rm).run s =
      (.ok (), writeFlagsOutputs (dataAccess u "load")
        (cmpSpec
          v (imm.signExtend n)) 0
        (BitVec.add next 1#64)) := by
  rcases hn with rfl | rfl
  · have hcontext : {ctx with operand_size := 64, address_size := asz, lock_prefix_present := false} = ctx := by
      cases ctx
      simp_all
    rw [← hcontext]
    unfold X86.Instructions.CMP_MEMv_IMMb
    simp only [writeFlagsOutputs, oracleSkip_zero]
    refine (specM_bind_run _ _ hea).trans ?_
    spec_bind_with hfetch
    spec_bind_rfl
    spec_bind_rfl
    refine (specM_bind_run _ _ (s := u) (value := addr) (by
      show (liftM (Handle_RIP_Relative_Address asz isRip off (BitVec.add next 1#64)) :
        X86.Runtime.SpecM X86.Exception (X86.State σ) (BitVec 64)).run u = _
      rw [hrip]; rfl)).trans ?_
    spec_run [
      Logical_Mem_Read => hread,
      X86.Instructions.Operations.CMP => cmp_operation _ 64 (by decide) _ _]
  · have hcontext : {ctx with operand_size := 32, address_size := asz, lock_prefix_present := false} = ctx := by
      cases ctx
      simp_all
    rw [← hcontext]
    unfold X86.Instructions.CMP_MEMv_IMMb
    simp only [writeFlagsOutputs, oracleSkip_zero]
    refine (specM_bind_run _ _ hea).trans ?_
    spec_bind_with hfetch
    spec_bind_rfl
    spec_bind_rfl
    refine (specM_bind_run _ _ (s := u) (value := addr) (by
      show (liftM (Handle_RIP_Relative_Address asz isRip off (BitVec.add next 1#64)) :
        X86.Runtime.SpecM X86.Exception (X86.State σ) (BitVec 64)).run u = _
      rw [hrip]; rfl)).trans ?_
    spec_run [
      Logical_Mem_Read => hread,
      X86.Instructions.Operations.CMP => cmp_operation _ 32 (by decide) _ _]

theorem cmp_m_imm8_step_read [Bindings] [MemoryModel σ] (s : X86.State σ)
    (h : ReadyToStep s) (pre : List UInt8)
    (hpre : ∀ p ∈ pre, ScanPrefix p) (hlen : pre.length ≤ 7) (n : Nat) (hn : n = 64 ∨ n = 32)
    (hsize : (scanContext s.DS (PrefixSegments.ofState s) pre).operand_size = n)
    (haddr : (scanContext s.DS (PrefixSegments.ofState s) pre).address_size = 64)
    (hrex2 : (scanContext s.DS (PrefixSegments.ofState s) pre).rex2_prefix_present = false)
    (hlock : (scanContext s.DS (PrefixSegments.ofState s) pre).lock_prefix_present = false)
    (am : AddrMode) (hv : am.Valid) (hctx : SegAddrContext (scanContext s.DS (PrefixSegments.ofState s) pre) am)
    (imm : BitVec 8)
    (hcode : BytesAt s s.RIP (pre ++ 0x83 :: am.modrm 7 :: (am.tail ++ immBytes 8 imm)))
    (hlow : s.RIP.toNat + (pre.length + 3 + am.tail.length) ≤ memoryLimit σ)
    (v : BitVec n)
    (hread : let ctx := scanContext s.DS (PrefixSegments.ofState s) pre
      let t := afterFetches (beforeFetch s) (pre.length + 3 + am.tail.length + 1)
      (Logical_Mem_Read (effSegment ctx (if am.isStack = true then s.SS else s.DS))
        (am.addrAt s (pre.length + 3 + am.tail.length)) n .Memory_Read .Normal_Alignment false).run t =
      (.ok v, dataAccess t "load")) :
    X86.Machine.step s translation events = some (.next (afterStep s (pre.length + 3 + am.tail.length) fun t =>
      writeFlagsOutputs (dataAccess t "load")
        (cmpSpec
          v (imm.signExtend n)) 0
        (BitVec.add s.RIP (BitVec.ofNat 64 (pre.length + 3 + am.tail.length))))) := by
  have hlen' : (pre ++ 0x83 :: am.modrm 7 :: (am.tail ++ immBytes 8 imm)).length =
      pre.length + 3 + am.tail.length := by simp; omega
  have hlow' : s.RIP.toNat + (pre ++ 0x83 :: am.modrm 7 :: (am.tail ++ immBytes 8 imm)).length ≤ memoryLimit σ := by
    rw [hlen']; exact hlow
  have h5 := am.tail_length_le
  have hdecode := decodeLegacy0_run_of_83_r7_memory s h _ pre.length (am.modrm 7)
    (by rw [AddrMode.modrmMod_modrm]; exact am.mod_ne_three) (AddrMode.modrmReg_modrm _ _) hcode hlow'
    (getElem?_pre_op _ _ _ _) (getElem?_pre_modrm _ _ _ _) (by omega) _ hrex2
  simp only [AddrMode.modrmMod_modrm, AddrMode.modrmRm_modrm] at hdecode
  have hea := memAlu_ea_seg_data s h pre 0x83 7 am hv (immBytes 8 imm) _ hctx hcode hlow' (by omega)
  have hc : BytesAt (beforeFetch s) (beforeFetch s).RIP
      (pre ++ 0x83 :: am.modrm 7 :: (am.tail ++ immBytes 8 imm)) := hcode
  have hfetch := memFetch_run_of_bytesAt_imm (beforeFetch s) (pre.length + 3 + am.tail.length)
    h.fetchReady hc hlow' 8 (by decide) imm (pre.length + 2 + am.tail.length)
    (getElem?_pre_imm pre 0x83 (am.modrm 7) am.tail imm) (by rw [hlen']; omega) (by omega)
  have hrip := handleRIPRelativeAddress_addrMode_run am (beforeFetch s)
    (BitVec.add s.RIP (BitVec.ofNat 64 (pre.length + 3 + am.tail.length)))
  rw [AddrMode.addr_of_gpr rfl] at hrip
  have hrip' : Handle_RIP_Relative_Address 64 am.isRip (am.offset (beforeFetch s))
      (BitVec.add (BitVec.add s.RIP (BitVec.ofNat 64 (pre.length + 2 + am.tail.length))) 1#64) =
        .ok (am.addrAt s (pre.length + 3 + am.tail.length)) := by
    rw [add_ofNat_add, show pre.length + 2 + am.tail.length + 1 = pre.length + 3 + am.tail.length by
      omega]
    exact hrip
  rw [cmp_m_imm8_form_read _ _ _ _ _ _ _ n hn hsize haddr hlock _ _ _ _ _ _ hea hfetch hrip' v hread,
    add_ofNat_add,
    show pre.length + 2 + am.tail.length + 1 = pre.length + 3 + am.tail.length by omega,
    show pre.length + 3 + am.tail.length + 8 / 8 = pre.length + 3 + am.tail.length + 1 by omega]
    at hdecode
  have hmode : In64BitMode (afterFetches (beforeFetch s) (pre.length + 3 + am.tail.length + 1)) :=
    in64BitMode_of_flatCode64 h.cpu.cs h.cpu.efer.lma
  apply eq_of_finishDecoded (fun t : X86.State σ => some (StepResult.next (finishStep t)))
  · exact h.ready.repeatClear
  exact step_scan_legacy0 s _ h pre 0x83 _ hpre (legacyOpcode_of_check _ ⟨by decide, by decide⟩)
    (by omega) hcode hlow' hdecode (hmode.of_cs_lma_eq rfl rfl)

end Decode

irq_rule Kernel.Proofs.Direct.UserStepBus.ReadAlu.cmp_m16_imm8_step_read
irq_rule Kernel.Proofs.Direct.UserStepBus.ReadAlu.cmp_m_imm8_step_read

variable {live : JobChannel.Startup.Window.Present} {i : Fin 16}

theorem cmp_m16_imm8 [inst : Bindings] (s : BusCpu) (A : AddressSpace)
    (am : AddrMode)
    (hv : am.Valid) (hx : am.rexX = 0) (hb : am.rexB = 0) (imm : BitVec 8) :
    Run live i s A am (4 + am.tail.length) 2
      (0x66 :: 0x83 :: am.modrm 7 :: (am.tail ++ immBytes 8 imm))
      (cmpMImm8Effect s.RIP (4 + am.tail.length) 16 am imm (viewOf A s)) := by
  letI := userFetchModel live i
  letI : MemoryLayout Uart.Bus := userLayout live i
  intro h backed sc sm ss hcode lin mapped cov
  have hread := read (inst := inst) (live := live) (i := i) (s := s) (A := A)
    (am := am) (len := (4 + am.tail.length)) (n := 16) (by unfold UserAccess.Width; decide)
    h backed sc sm ss mapped cov
  have hlow : s.RIP.toNat + (4 + am.tail.length) ≤ memoryLimit Uart.Bus := by
    have := am.tail_length_le
    have := hcode.below (by simp) (by simp; omega)
    simp only [List.length_cons, List.length_append, immBytes_length] at this
    omega
  have hstep := IRQ.Library.Kernel.Proofs.Direct.UserStepBus.ReadAlu.cmp_m16_imm8_step_read
    s h [0x66] (by simpa using scanPrefix_66) (by simp)
    (by exact rfl)
    (by rfl) (by rfl)
    (by rfl) am hv
    (by exact (AddrContext.osz _ am hx hb).toSeg) imm
    hcode.bytesAt hlow (memLoad (viewOf A s).external lin 16)
      (by exact hread)
  refine ⟨_, hstep, armed_of_fixedPart h (fixedPart_afterStep_loadFlags _ _ _ _ _) rfl,
    ⟨IRQ.Library.X86Proofs.afterStep_loadWriteFlagsOutputs_rip h _ _ _ _, trivial, StatusFlagsOutcome.allows_store ?_ _,
      AgreesExcept.afterStep_loadWriteFlagsOutputs s _ _ _ _⟩⟩
  · exact StatusFlagsOutcome.allows_ofStatusFlags _

theorem cmp_m16_imm8_rex [inst : Bindings] (s : BusCpu) (A : AddressSpace)
    (rex : UInt8) (hrex : RexNoWPrefix rex.toBitVec) (am : AddrMode)
    (hv : am.Valid) (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) (imm : BitVec 8) :
    Run live i s A am (5 + am.tail.length) 2
      (0x66 :: rex :: 0x83 :: am.modrm 7 :: (am.tail ++ immBytes 8 imm))
      (cmpMImm8Effect s.RIP (5 + am.tail.length) 16 am imm (viewOf A s)) := by
  letI := userFetchModel live i
  letI : MemoryLayout Uart.Bus := userLayout live i
  intro h backed sc sm ss hcode lin mapped cov
  have hread := read (inst := inst) (live := live) (i := i) (s := s) (A := A)
    (am := am) (len := (5 + am.tail.length)) (n := 16) (by unfold UserAccess.Width; decide)
    h backed sc sm ss mapped cov
  have hr := hrex.rexPrefix
  have hlow : s.RIP.toNat + (5 + am.tail.length) ≤ memoryLimit Uart.Bus := by
    have := am.tail_length_le
    have := hcode.below (by simp) (by simp; omega)
    simp only [List.length_cons, List.length_append, immBytes_length] at this
    omega
  have hstep := IRQ.Library.Kernel.Proofs.Direct.UserStepBus.ReadAlu.cmp_m16_imm8_step_read
    s h [0x66, rex] (by simp [scanPrefix_66, hr.scanPrefix]) (by simp)
    (by rw [scanContext_66_rex _ _ hr]; exact hrex.operand_size_osz s.DS)
    (by rw [scanContext_66_rex _ _ hr]; rfl) (by rw [scanContext_66_rex _ _ hr]; rfl)
    (by rw [scanContext_66_rex _ _ hr]; rfl) am hv
    (by rw [scanContext_66_rex _ _ hr]; exact (AddrContext.oszRex _ _ am hx hb).toSeg) imm
    hcode.bytesAt hlow (memLoad (viewOf A s).external lin 16)
      (by rw [scanContext_66_rex _ _ hr]; exact hread)
  refine ⟨_, hstep, armed_of_fixedPart h (fixedPart_afterStep_loadFlags _ _ _ _ _) rfl,
    ⟨IRQ.Library.X86Proofs.afterStep_loadWriteFlagsOutputs_rip h _ _ _ _, trivial, StatusFlagsOutcome.allows_store ?_ _,
      AgreesExcept.afterStep_loadWriteFlagsOutputs s _ _ _ _⟩⟩
  · exact StatusFlagsOutcome.allows_ofStatusFlags _

theorem cmp_m32_imm8 [inst : Bindings] (s : BusCpu) (A : AddressSpace)
    (am : AddrMode)
    (hv : am.Valid) (hx : am.rexX = 0) (hb : am.rexB = 0) (imm : BitVec 8) :
    Run live i s A am (3 + am.tail.length) 4
      (0x83 :: am.modrm 7 :: (am.tail ++ immBytes 8 imm))
      (cmpMImm8Effect s.RIP (3 + am.tail.length) 32 am imm (viewOf A s)) := by
  letI := userFetchModel live i
  letI : MemoryLayout Uart.Bus := userLayout live i
  intro h backed sc sm ss hcode lin mapped cov
  have hread := read (inst := inst) (live := live) (i := i) (s := s) (A := A)
    (am := am) (len := (3 + am.tail.length)) (n := 32) (by unfold UserAccess.Width; decide)
    h backed sc sm ss mapped cov
  have hlow : s.RIP.toNat + (3 + am.tail.length) ≤ memoryLimit Uart.Bus := by
    have := am.tail_length_le
    have := hcode.below (by simp) (by simp; omega)
    simp only [List.length_cons, List.length_append, immBytes_length] at this
    omega
  have hstep := IRQ.Library.Kernel.Proofs.Direct.UserStepBus.ReadAlu.cmp_m_imm8_step_read
    s h [] (by simp) (by simp) 32 (.inr rfl)
    (by exact rfl)
    (by rfl) (by rfl)
    (by rfl) am hv
    (by exact (AddrContext.legacy _ am hx hb).toSeg) imm
    hcode.bytesAt hlow (memLoad (viewOf A s).external lin 32)
      (by exact hread)
  refine ⟨_, hstep, armed_of_fixedPart h (fixedPart_afterStep_loadFlags _ _ _ _ _) rfl,
    ⟨IRQ.Library.X86Proofs.afterStep_loadWriteFlagsOutputs_rip h _ _ _ _, trivial, StatusFlagsOutcome.allows_store ?_ _,
      AgreesExcept.afterStep_loadWriteFlagsOutputs s _ _ _ _⟩⟩
  · exact StatusFlagsOutcome.allows_ofStatusFlags _

theorem cmp_m32_imm8_rex [inst : Bindings] (s : BusCpu) (A : AddressSpace)
    (rex : UInt8) (hrex : RexNoWPrefix rex.toBitVec) (am : AddrMode)
    (hv : am.Valid) (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) (imm : BitVec 8) :
    Run live i s A am (4 + am.tail.length) 4
      (rex :: 0x83 :: am.modrm 7 :: (am.tail ++ immBytes 8 imm))
      (cmpMImm8Effect s.RIP (4 + am.tail.length) 32 am imm (viewOf A s)) := by
  letI := userFetchModel live i
  letI : MemoryLayout Uart.Bus := userLayout live i
  intro h backed sc sm ss hcode lin mapped cov
  have hread := read (inst := inst) (live := live) (i := i) (s := s) (A := A)
    (am := am) (len := (4 + am.tail.length)) (n := 32) (by unfold UserAccess.Width; decide)
    h backed sc sm ss mapped cov
  have hr := hrex.rexPrefix
  have hlow : s.RIP.toNat + (4 + am.tail.length) ≤ memoryLimit Uart.Bus := by
    have := am.tail_length_le
    have := hcode.below (by simp) (by simp; omega)
    simp only [List.length_cons, List.length_append, immBytes_length] at this
    omega
  have hstep := IRQ.Library.Kernel.Proofs.Direct.UserStepBus.ReadAlu.cmp_m_imm8_step_read
    s h [rex] (by simpa using hr.scanPrefix) (by simp) 32 (.inr rfl)
    (by rw [scanContext_rex _ _ hr]; exact hrex.operand_size s.DS)
    (by rw [scanContext_rex _ _ hr]; rfl) (by rw [scanContext_rex _ _ hr]; rfl)
    (by rw [scanContext_rex _ _ hr]; rfl) am hv
    (by rw [scanContext_rex _ _ hr]; exact (AddrContext.rex _ _ am hx hb).toSeg) imm
    hcode.bytesAt hlow (memLoad (viewOf A s).external lin 32)
      (by rw [scanContext_rex _ _ hr]; exact hread)
  refine ⟨_, hstep, armed_of_fixedPart h (fixedPart_afterStep_loadFlags _ _ _ _ _) rfl,
    ⟨IRQ.Library.X86Proofs.afterStep_loadWriteFlagsOutputs_rip h _ _ _ _, trivial, StatusFlagsOutcome.allows_store ?_ _,
      AgreesExcept.afterStep_loadWriteFlagsOutputs s _ _ _ _⟩⟩
  · exact StatusFlagsOutcome.allows_ofStatusFlags _

theorem cmp_m64_imm8 [inst : Bindings] (s : BusCpu) (A : AddressSpace)
    (rex : UInt8) (hrex : RexWPrefix rex.toBitVec) (am : AddrMode)
    (hv : am.Valid) (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) (imm : BitVec 8) :
    Run live i s A am (4 + am.tail.length) 8
      (rex :: 0x83 :: am.modrm 7 :: (am.tail ++ immBytes 8 imm))
      (cmpMImm8Effect s.RIP (4 + am.tail.length) 64 am imm (viewOf A s)) := by
  letI := userFetchModel live i
  letI : MemoryLayout Uart.Bus := userLayout live i
  intro h backed sc sm ss hcode lin mapped cov
  have hread := read (inst := inst) (live := live) (i := i) (s := s) (A := A)
    (am := am) (len := (4 + am.tail.length)) (n := 64) (by unfold UserAccess.Width; decide)
    h backed sc sm ss mapped cov
  have hr := hrex.rexPrefix
  have hlow : s.RIP.toNat + (4 + am.tail.length) ≤ memoryLimit Uart.Bus := by
    have := am.tail_length_le
    have := hcode.below (by simp) (by simp; omega)
    simp only [List.length_cons, List.length_append, immBytes_length] at this
    omega
  have hstep := IRQ.Library.Kernel.Proofs.Direct.UserStepBus.ReadAlu.cmp_m_imm8_step_read
    s h [rex] (by simpa using hr.scanPrefix) (by simp) 64 (.inl rfl)
    (by rw [scanContext_rex _ _ hr]; exact hrex.operand_size s.DS)
    (by rw [scanContext_rex _ _ hr]; rfl) (by rw [scanContext_rex _ _ hr]; rfl)
    (by rw [scanContext_rex _ _ hr]; rfl) am hv
    (by rw [scanContext_rex _ _ hr]; exact (AddrContext.rex _ _ am hx hb).toSeg) imm
    hcode.bytesAt hlow (memLoad (viewOf A s).external lin 64)
      (by rw [scanContext_rex _ _ hr]; exact hread)
  refine ⟨_, hstep, armed_of_fixedPart h (fixedPart_afterStep_loadFlags _ _ _ _ _) rfl,
    ⟨IRQ.Library.X86Proofs.afterStep_loadWriteFlagsOutputs_rip h _ _ _ _, trivial, StatusFlagsOutcome.allows_store ?_ _,
      AgreesExcept.afterStep_loadWriteFlagsOutputs s _ _ _ _⟩⟩
  · exact StatusFlagsOutcome.allows_ofStatusFlags _

end Kernel.Proofs.Direct.UserStepBus.ReadAlu
