import Kernel.Proofs.UserStepBusStoreRule

namespace Kernel.Proofs.Direct.UserStepBus
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Machine (AddressSpace)
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

inductive MovImmWidth : UInt8 → Nat → Nat → Prop
  | byte : MovImmWidth 0xC6 8 8
  | word : MovImmWidth 0xC7 16 16
  | dword : MovImmWidth 0xC7 32 32
  | qword : MovImmWidth 0xC7 32 64

section Step
variable {σ : Type} [PhysicalMemory σ]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ]

omit events in
theorem movImm_form_of_write [Bindings] (s t u z : X86.State σ)
    (ip : BitVec 64) (ctx : Instruction_Context) (mod : BitVec 2) (rm : BitVec 3)
    {op : UInt8} {k n : Nat} (width : MovImmWidth op k n)
    (hsize : n = 8 ∨ ctx.operand_size = n) (haddr : ctx.address_size = 64)
    (hlock : ctx.lock_prefix_present = false) (off next addr : BitVec 64) (seg : Segment)
    (isRip : Bool) {baseUsesRsp : Bool} (imm : BitVec k)
    (hea : (Effective_Address 64 ctx mod rm 1 ip).run s =
      (.ok (off, seg, next, isRip, baseUsesRsp), t))
    (hfetch : (Mem_Fetch next k).run t = (.ok imm, u))
    (hrip : Handle_RIP_Relative_Address 64 isRip off
      (BitVec.add next (BitVec.ofNat 64 (k / 8))) = .ok addr)
    (hwrite : (Logical_Mem_Write (size := n) seg addr (imm.signExtend n)
        .Normal_Alignment false false .Memory_Type_Unknown false).run
        (withNextIP u (BitVec.add next (BitVec.ofNat 64 (k / 8)))) = (.ok (), z)) :
    (if op = 0xC6 then (X86.Instructions.MOV_MEMb_IMMb_1 ip ctx mod rm).run s
     else (X86.Instructions.MOV_MEMv_IMMz_1 ip ctx mod rm).run s) = (.ok (), z) := by
  cases width with
  | byte =>
    rw [ite_eq_left rfl]
    have hcontext : {ctx with address_size := 64, lock_prefix_present := false} = ctx := by
      cases ctx
      simp_all
    rw [← hcontext]
    unfold X86.Instructions.MOV_MEMb_IMMb_1
    have hrip' : ∀ X, X = BitVec.add next 1#64 →
        Handle_RIP_Relative_Address 64 isRip off X = .ok addr := fun X hX => hX ▸ hrip
    refine (specM_bind_run _ _ hea).trans ?_
    repeat spec_bind_rfl
    spec_bind_with hfetch
    iterate 2 spec_bind_rfl
    refine (specM_bind_run _ _ (s := u) (value := addr) (by rw [hrip' _ ?_]; rfl; rfl)).trans ?_
    spec_run [Logical_Mem_Write => hwrite]
  | word =>
    rw [ite_eq_right (by decide : (0xC7 : UInt8) ≠ 0xC6)]
    have hcontext :
        {ctx with operand_size := 16, address_size := 64, lock_prefix_present := false} = ctx := by
      cases ctx
      simp_all
    rw [← hcontext]
    unfold X86.Instructions.MOV_MEMv_IMMz_1
    have hrip' : ∀ X, X = BitVec.add next 2#64 →
        Handle_RIP_Relative_Address 64 isRip off X = .ok addr := fun X hX => hX ▸ hrip
    refine (specM_bind_run _ _ hea).trans ?_
    repeat spec_bind_rfl
    spec_bind_with hfetch
    iterate 3 spec_bind_rfl
    refine (specM_bind_run _ _ (s := u) (value := addr) (by rw [hrip' _ ?_]; rfl; rfl)).trans ?_
    spec_run [Logical_Mem_Write => hwrite]
  | dword =>
    rw [ite_eq_right (by decide : (0xC7 : UInt8) ≠ 0xC6)]
    have hcontext :
        {ctx with operand_size := 32, address_size := 64, lock_prefix_present := false} = ctx := by
      cases ctx
      simp_all
    rw [← hcontext]
    unfold X86.Instructions.MOV_MEMv_IMMz_1
    have hrip' : ∀ X, X = BitVec.add next 4#64 →
        Handle_RIP_Relative_Address 64 isRip off X = .ok addr := fun X hX => hX ▸ hrip
    refine (specM_bind_run _ _ hea).trans ?_
    repeat spec_bind_rfl
    spec_bind_with hfetch
    iterate 3 spec_bind_rfl
    refine (specM_bind_run _ _ (s := u) (value := addr) (by rw [hrip' _ ?_]; rfl; rfl)).trans ?_
    spec_run [Logical_Mem_Write => hwrite]
  | qword =>
    rw [ite_eq_right (by decide : (0xC7 : UInt8) ≠ 0xC6)]
    have hcontext :
        {ctx with operand_size := 64, address_size := 64, lock_prefix_present := false} = ctx := by
      cases ctx
      simp_all
    rw [← hcontext]
    unfold X86.Instructions.MOV_MEMv_IMMz_1
    have hrip' : ∀ X, X = BitVec.add next 4#64 →
        Handle_RIP_Relative_Address 64 isRip off X = .ok addr := fun X hX => hX ▸ hrip
    refine (specM_bind_run _ _ hea).trans ?_
    repeat spec_bind_rfl
    spec_bind_with hfetch
    iterate 3 spec_bind_rfl
    refine (specM_bind_run _ _ (s := u) (value := addr) (by rw [hrip' _ ?_]; rfl; rfl)).trans ?_
    spec_run [Logical_Mem_Write => hwrite]

theorem movImm_step_of_write [Bindings] [MemoryModel σ] (s : X86.State σ)
    (h : ReadyToStep s) (pre : List UInt8)
    (hpre : ∀ p ∈ pre, ScanPrefix p) (hlen : pre.length ≤ 4)
    (ctx : Instruction_Context) (scan : scanContext s.DS (PrefixSegments.ofState s) pre = ctx)
    {op : UInt8} {k n : Nat} (width : MovImmWidth op k n)
    (hsize : n = 8 ∨ ctx.operand_size = n)
    (haddr : ctx.address_size = 64) (hrex2 : ctx.rex2_prefix_present = false)
    (hlock : ctx.lock_prefix_present = false) (hseg : ctx.seg_prefix_present = false)
    (am : AddrMode) (hv : am.Valid) (hctx : SegAddrContext ctx am) (imm : BitVec k)
    (hcode : BytesAt s s.RIP (pre ++ op :: am.modrm 0 :: (am.tail ++ immBytes k imm)))
    (hlow : s.RIP.toNat + (pre.length + (2 + k / 8) + am.tail.length) ≤ memoryLimit σ)
    (z : X86.State σ)
    (hwrite : StoreWrite s am (pre.length + (2 + k / 8) + am.tail.length) (imm.signExtend n) z)
    (hrep : z.Repeat_String_Operation = false) (hcs : z.CS = s.CS)
    (hlma : z.IA32_EFER.LMA = s.IA32_EFER.LMA) :
    X86.Machine.step s translation events = some (.next (finishStep z)) := by
  subst ctx
  have hop : op = 0xC6 ∨ op = 0xC7 := by cases width <;> decide
  have hk : k = 8 ∨ k = 16 ∨ k = 32 := by cases width <;> decide
  have legacy : LegacyOpcode op.toBitVec := by
    rcases hop with rfl|rfl <;> exact legacyOpcode_of_check _ ⟨by decide, by decide⟩
  have h5 := am.tail_length_le
  have hlen' : (pre ++ op :: am.modrm 0 :: (am.tail ++ immBytes k imm)).length =
      pre.length + (2 + k / 8) + am.tail.length := by
    simp only [List.length_append, List.length_cons, immBytes_length]; omega
  have hlow' : s.RIP.toNat +
      (pre ++ op :: am.modrm 0 :: (am.tail ++ immBytes k imm)).length ≤ memoryLimit σ := by
    rw [hlen']; exact hlow
  have hea := memAlu_ea_seg_data s h pre op 0 am hv (immBytes k imm) _ hctx hcode hlow' (by omega)
  rw [effSegment_of_not hseg] at hea
  have hc : BytesAt (beforeFetch s) (beforeFetch s).RIP
      (pre ++ op :: am.modrm 0 :: (am.tail ++ immBytes k imm)) := hcode
  have hfetch := memFetch_run_of_bytesAt_imm (beforeFetch s) (pre.length + 3 + am.tail.length)
    h.fetchReady hc hlow' k (by omega) imm (pre.length + 2 + am.tail.length)
    (getElem?_pre_imm pre op (am.modrm 0) am.tail imm) (by rw [hlen']; omega) (by omega)
  rw [show pre.length + 3 + am.tail.length + k / 8 =
      pre.length + (2 + k / 8) + am.tail.length + 1 by omega] at hfetch
  have endEq : pre.length + 2 + am.tail.length + k / 8 =
      pre.length + (2 + k / 8) + am.tail.length := by omega
  have hrip := handleRIPRelativeAddress_addrMode_run am (beforeFetch s)
    (BitVec.add s.RIP (BitVec.ofNat 64 (pre.length + (2 + k / 8) + am.tail.length)))
  rw [AddrMode.addr_of_gpr rfl] at hrip
  have form := movImm_form_of_write _ _ _ z _ _ _ _ width hsize haddr hlock
    _ _ (am.addrAt s (pre.length + (2 + k / 8) + am.tail.length)) _ _ imm hea hfetch
    (by rw [add_ofNat_add, endEq]; exact hrip)
    (by rw [add_ofNat_add, endEq]; exact hwrite)
  have mode : In64BitMode s := in64BitMode_of_flatCode64 h.cpu.cs h.cpu.efer.lma
  apply eq_of_finishDecoded (fun t : X86.State σ => some (StepResult.next (finishStep t)))
  · exact hrep
  refine step_scan_legacy0 s _ h pre op _ hpre legacy (by omega) hcode hlow' ?_
    (mode.of_cs_lma_eq hcs hlma)
  rcases hop with rfl | rfl
  · have dec := decodeLegacy0_run_of_C6_memory_at s h _ pre.length (am.modrm 0)
      (by rw [AddrMode.modrmMod_modrm]; exact am.mod_ne_three) (AddrMode.modrmReg_modrm _ _) hcode
      hlow' (getElem?_pre_op _ _ _ _) (getElem?_pre_modrm _ _ _ _) (by omega) _ hrex2
    rw [ite_eq_left rfl] at form
    rw [dec, AddrMode.modrmMod_modrm, AddrMode.modrmRm_modrm, form]
  · have dec := decodeLegacy0_run_of_C7_memory s h _ pre.length (am.modrm 0)
      (by rw [AddrMode.modrmMod_modrm]; exact am.mod_ne_three) (AddrMode.modrmReg_modrm _ _) hcode
      hlow' (getElem?_pre_op _ _ _ _) (getElem?_pre_modrm _ _ _ _) (by omega) _ hrex2
    rw [ite_eq_right (by decide : (0xC7 : UInt8) ≠ 0xC6)] at form
    rw [dec, AddrMode.modrmMod_modrm, AddrMode.modrmRm_modrm, form]

end Step

irq_rule Kernel.Proofs.Direct.UserStepBus.movImm_step_of_write

variable {live : JobChannel.Startup.Window.Present} {i : Fin 16}

theorem mov_m32_imm32 [inst : Bindings] (s : BusCpu) (A : AddressSpace)
    (am : AddrMode) (hv : am.Valid)
      (hx : am.rexX = 0) (hb : am.rexB = 0) (imm : BitVec 32) :
    StoreForm live i s A
      (0xC7 :: am.modrm 0 :: (am.tail ++ immBytes 32 imm)) am (6 + am.tail.length) imm := by
  letI := userFetchModel live i
  have := am.tail_length_le
  refine storeForm_of_write (by unfold UserAccess.Width; decide)
    (by simp only [List.length_cons, List.length_append, immBytes_length]; omega)
    (by omega) (by omega) ?_
  intro h hc low u write
  refine IRQ.Library.Kernel.Proofs.Direct.UserStepBus.movImm_step_of_write s h
    [] (by simp) (by decide) _ rfl .dword (.inr rfl)
    rfl rfl rfl rfl am hv (AddrContext.legacy _ am hx hb).toSeg imm hc low u ?_
  rw [BitVec.signExtend_eq]
  exact write

theorem mov_m64_imm32 [inst : Bindings] (s : BusCpu) (A : AddressSpace)
    (rex : UInt8) (hr : RexWPrefix rex.toBitVec) (am : AddrMode) (hv : am.Valid)
      (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) (imm : BitVec 32) :
    StoreForm live i s A
      (rex :: 0xC7 :: am.modrm 0 :: (am.tail ++ immBytes 32 imm)) am (7 + am.tail.length) (imm.signExtend 64) := by
  letI := userFetchModel live i
  have := am.tail_length_le
  refine storeForm_of_write (by unfold UserAccess.Width; decide)
    (by simp only [List.length_cons, List.length_append, immBytes_length]; omega)
    (by omega) (by omega) ?_
  intro h hc low u write
  refine IRQ.Library.Kernel.Proofs.Direct.UserStepBus.movImm_step_of_write s h
    [rex] (by simpa using hr.rexPrefix.scanPrefix) (by simp)
    _ (scanContext_rex _ _ hr.rexPrefix) .qword (.inr (hr.operand_size s.DS))
    rfl rfl rfl rfl am hv (AddrContext.rex _ _ am hx hb).toSeg imm hc low u ?_
  exact write

theorem mov_m8_imm8 [inst : Bindings] (s : BusCpu) (A : AddressSpace)
    (am : AddrMode) (hv : am.Valid)
      (hx : am.rexX = 0) (hb : am.rexB = 0) (imm : BitVec 8) :
    StoreForm live i s A
      (0xC6 :: am.modrm 0 :: (am.tail ++ immBytes 8 imm)) am (3 + am.tail.length) imm := by
  letI := userFetchModel live i
  have := am.tail_length_le
  refine storeForm_of_write (by unfold UserAccess.Width; decide)
    (by simp only [List.length_cons, List.length_append, immBytes_length]; omega)
    (by omega) (by omega) ?_
  intro h hc low u write
  refine IRQ.Library.Kernel.Proofs.Direct.UserStepBus.movImm_step_of_write s h
    [] (by simp) (by decide) _ rfl .byte (.inl rfl)
    rfl rfl rfl rfl am hv (AddrContext.legacy _ am hx hb).toSeg imm hc low u ?_
  rw [BitVec.signExtend_eq]
  exact write

theorem mov_m8_imm8_rex [inst : Bindings] (s : BusCpu) (A : AddressSpace)
    (rex : UInt8) (hr : RexPrefix rex.toBitVec) (am : AddrMode) (hv : am.Valid)
      (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) (imm : BitVec 8) :
    StoreForm live i s A
      (rex :: 0xC6 :: am.modrm 0 :: (am.tail ++ immBytes 8 imm)) am (4 + am.tail.length) imm := by
  letI := userFetchModel live i
  have := am.tail_length_le
  refine storeForm_of_write (by unfold UserAccess.Width; decide)
    (by simp only [List.length_cons, List.length_append, immBytes_length]; omega)
    (by omega) (by omega) ?_
  intro h hc low u write
  refine IRQ.Library.Kernel.Proofs.Direct.UserStepBus.movImm_step_of_write s h
    [rex] (by simpa using hr.scanPrefix) (by simp)
    _ (scanContext_rex _ _ hr) .byte (.inl rfl)
    rfl rfl rfl rfl am hv (AddrContext.rex _ _ am hx hb).toSeg imm hc low u ?_
  rw [BitVec.signExtend_eq]
  exact write

theorem mov_m16_imm16 [inst : Bindings] (s : BusCpu) (A : AddressSpace)
    (am : AddrMode) (hv : am.Valid)
      (hx : am.rexX = 0) (hb : am.rexB = 0) (imm : BitVec 16) :
    StoreForm live i s A
      (0x66 :: 0xC7 :: am.modrm 0 :: (am.tail ++ immBytes 16 imm)) am (5 + am.tail.length) imm := by
  letI := userFetchModel live i
  have := am.tail_length_le
  refine storeForm_of_write (by unfold UserAccess.Width; decide)
    (by simp only [List.length_cons, List.length_append, immBytes_length]; omega)
    (by omega) (by omega) ?_
  intro h hc low u write
  refine IRQ.Library.Kernel.Proofs.Direct.UserStepBus.movImm_step_of_write s h
    [0x66] (by simpa using scanPrefix_66) (by decide) _ rfl .word (.inr rfl)
    rfl rfl rfl rfl am hv (AddrContext.osz _ am hx hb).toSeg imm hc low u ?_
  rw [BitVec.signExtend_eq]
  exact write

theorem mov_m16_imm16_rex [inst : Bindings] (s : BusCpu) (A : AddressSpace)
    (rex : UInt8) (hr : RexNoWPrefix rex.toBitVec) (am : AddrMode) (hv : am.Valid)
      (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) (imm : BitVec 16) :
    StoreForm live i s A
      (0x66 :: rex :: 0xC7 :: am.modrm 0 :: (am.tail ++ immBytes 16 imm)) am (6 + am.tail.length) imm := by
  letI := userFetchModel live i
  have := am.tail_length_le
  refine storeForm_of_write (by unfold UserAccess.Width; decide)
    (by simp only [List.length_cons, List.length_append, immBytes_length]; omega)
    (by omega) (by omega) ?_
  intro h hc low u write
  refine IRQ.Library.Kernel.Proofs.Direct.UserStepBus.movImm_step_of_write s h
    [0x66, rex] (by simp [scanPrefix_66, hr.rexPrefix.scanPrefix]) (by simp)
    _ (scanContext_66_rex _ _ hr.rexPrefix) .word (.inr (hr.operand_size_osz s.DS))
    rfl rfl rfl rfl am hv (AddrContext.oszRex _ _ am hx hb).toSeg imm hc low u ?_
  rw [BitVec.signExtend_eq]
  exact write

theorem mov_m32_imm32_rex [inst : Bindings] (s : BusCpu) (A : AddressSpace)
    (rex : UInt8) (hr : RexNoWPrefix rex.toBitVec) (am : AddrMode) (hv : am.Valid)
      (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) (imm : BitVec 32) :
    StoreForm live i s A
      (rex :: 0xC7 :: am.modrm 0 :: (am.tail ++ immBytes 32 imm)) am (7 + am.tail.length) imm := by
  letI := userFetchModel live i
  have := am.tail_length_le
  refine storeForm_of_write (by unfold UserAccess.Width; decide)
    (by simp only [List.length_cons, List.length_append, immBytes_length]; omega)
    (by omega) (by omega) ?_
  intro h hc low u write
  refine IRQ.Library.Kernel.Proofs.Direct.UserStepBus.movImm_step_of_write s h
    [rex] (by simpa using hr.rexPrefix.scanPrefix) (by simp)
    _ (scanContext_rex _ _ hr.rexPrefix) .dword (.inr (hr.operand_size s.DS))
    rfl rfl rfl rfl am hv (AddrContext.rex _ _ am hx hb).toSeg imm hc low u ?_
  rw [BitVec.signExtend_eq]
  exact write

end Kernel.Proofs.Direct.UserStepBus
