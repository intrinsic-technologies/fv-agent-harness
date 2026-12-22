import Kernel.Proofs.UserStepBusMovLoadAny
import X86Proofs.Instructions.Movzx.Generated.RM8.Step
import X86Proofs.Instructions.Movzx.Generated.RM16.Step
import X86Proofs.Instructions.Movsx.Generated.RM8.Step
import X86Proofs.Instructions.Movsxd.Generated.RM32.Step

namespace Kernel.Proofs.Direct.UserStepBus.Extend
open X86 X86.Helpers X86.Machine X86Proofs
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {σ : Type} [PhysicalMemory σ]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ]

omit events in
theorem movzx_r32_m8_form_of_read [Bindings] {asz : Int} (s t : X86.State σ)
    (ip : BitVec 64)
    (ctx : Instruction_Context)
    (mod : BitVec 2) (reg rm : BitVec 3)
    (hsize : ctx.operand_size = 32)
    (haddr : ctx.address_size = asz) (hlock : ctx.lock_prefix_present = false)
    (off next addr : BitVec 64) (seg : Segment) (isRip : Bool) {baseUsesRsp : Bool}
    (hea : (Effective_Address asz ctx mod rm 1 ip).run s =
      (.ok (off, seg, next, isRip, baseUsesRsp), t))
    (hrip : Handle_RIP_Relative_Address asz isRip off next = .ok addr)
    (v : BitVec 8)
    (hread : (Logical_Mem_Read seg addr 8 .Memory_Read .Normal_Alignment false).run t =
      (.ok v, dataAccess t "load"))
    (hmode : In64BitMode t) :
    (X86.Instructions.MOVZX_GPRv_MEMb_1 ip ctx mod reg rm).run s =
      let dst : Operand 32 := .reg (gprNumber ctx.rex_r4 ctx.rex_r3 reg)
      (.ok (), writeResult (dataAccess t "load") dst
        (movzxSpec 32 v) next) := by
  have hcontext :
      {ctx with
        operand_size := 32, address_size := asz,
        lock_prefix_present := false} = ctx := by
    cases ctx
    simp_all
  rw [← hcontext]
  unfold X86.Instructions.MOVZX_GPRv_MEMb_1
  simp only [writeResult, Operand.write_reg32]
  refine (specM_bind_run _ _ hea).trans ?_
  refine (specM_bind_run _ _ (s := t) (value := addr) (by rw [hrip]; rfl)).trans ?_
  spec_run [
    Logical_Mem_Read => hread,
    liftM => movzx_operation_of_sizes _ 8 32 (by decide) (by decide) _,
    Write_GPR => writeGPR32_run _ _ _ (hmode.of_cs_lma_eq rfl rfl)]

theorem movzx_r32_m8_step_of_read [Bindings] [MemoryModel σ] (s : X86.State σ) (h : ReadyToStep s)
    (pre : List UInt8)
    (hpre : ∀ p ∈ pre, ScanPrefix p) (hlen : pre.length ≤ 7)
    (hsize : (scanContext s.DS (PrefixSegments.ofState s) pre).operand_size = 32)
    (haddr : (scanContext s.DS (PrefixSegments.ofState s) pre).address_size = 64)
    (hrex2 : (scanContext s.DS (PrefixSegments.ofState s) pre).rex2_prefix_present = false)
    (hlock : (scanContext s.DS (PrefixSegments.ofState s) pre).lock_prefix_present = false)
    (reg : BitVec 3) (am : AddrMode) (hv : am.Valid)
    (hctx : SegAddrContext (scanContext s.DS (PrefixSegments.ofState s) pre) am)
    (hcode : BytesAt s s.RIP (pre ++ 0x0F :: 0xB6 :: am.modrm reg :: am.tail))
    (hlow : s.RIP.toNat + (pre.length + 3 + am.tail.length) ≤ memoryLimit σ)
    (v : BitVec 8)
    (hread : (Logical_Mem_Read
        (effSegment (scanContext s.DS (PrefixSegments.ofState s) pre)
          (if am.isStack = true then s.SS else s.DS))
        (am.addrAt s (pre.length + 3 + am.tail.length)) 8 .Memory_Read .Normal_Alignment
        false).run (afterFetches (beforeFetch s) (pre.length + 3 + am.tail.length + 1)) =
      (.ok v, dataAccess (afterFetches (beforeFetch s) (pre.length + 3 + am.tail.length + 1))
        "load")) :
    let ctx := scanContext s.DS (PrefixSegments.ofState s) pre
    let dst : Operand 32 := .reg (gprNumber ctx.rex_r4 ctx.rex_r3 reg)
    X86.Machine.step s translation events = some (.next (afterStep s (pre.length + 3 + am.tail.length) fun t =>
      writeResult (dataAccess t "load") dst
        (movzxSpec 32 v)
        (BitVec.add s.RIP (BitVec.ofNat 64 (pre.length + 3 + am.tail.length))))) := by
  intro ctx dst
  have hlen' : (pre ++ 0x0F :: 0xB6 :: am.modrm reg :: am.tail).length =
      pre.length + 3 + am.tail.length := by simp; omega
  have hlow' : s.RIP.toNat +
      (pre ++ 0x0F :: 0xB6 :: am.modrm reg :: am.tail).length ≤ memoryLimit σ := by
    rw [hlen']; exact hlow
  have h5 := am.tail_length_le
  have hmode (k : Nat) : In64BitMode (afterFetches (beforeFetch s) k) :=
    in64BitMode_of_flatCode64 h.cpu.cs h.cpu.efer.lma
  have hrip := handleRIPRelativeAddress_addrMode_run am (beforeFetch s)
    (BitVec.add s.RIP (BitVec.ofNat 64 (pre.length + 3 + am.tail.length)))
  rw [AddrMode.addr_of_gpr rfl] at hrip
  have hdecode := decodeLegacy1_run_of_B6_memory s h _ hrex2 (am.modrm reg)
    (by rw [AddrMode.modrmMod_modrm]; exact am.mod_ne_three) _ (pre.length + 1) (by omega)
    (getElem?_pre_esc_op _ _ _ _) (getElem?_pre_esc_modrm _ _ _ _) hcode hlow'
  simp only [AddrMode.modrmMod_modrm, AddrMode.modrmReg_modrm, AddrMode.modrmRm_modrm] at hdecode
  have hcode2 : BytesAt s s.RIP
      ((pre ++ [(0x0F : UInt8)]) ++ 0xB6 :: am.modrm reg :: (am.tail ++ [])) := by
    simpa using hcode
  have hlow2 : s.RIP.toNat +
      ((pre ++ [(0x0F : UInt8)]) ++ 0xB6 :: am.modrm reg :: (am.tail ++ [])).length ≤ memoryLimit σ := by
    simp only [List.length_append, List.length_cons, List.length_nil]; omega
  have hea := memAlu_ea_seg_data s h (pre ++ [0x0F]) 0xB6 reg am hv [] _ hctx hcode2 hlow2
    (by simp; omega)
  rw [show (pre ++ [(0x0F : UInt8)]).length = pre.length + 1 by simp,
    show pre.length + 1 + 2 + am.tail.length = pre.length + 3 + am.tail.length by omega,
    show pre.length + 1 + 3 + am.tail.length = pre.length + 3 + am.tail.length + 1 by omega] at hea
  rw [movzx_r32_m8_form_of_read _ _ _ _ _ _ _ hsize haddr hlock _ _ _ _ _ hea hrip v hread (hmode _)]
    at hdecode
  apply eq_of_finishDecoded (fun t : X86.State σ => some (StepResult.next (finishStep t)))
  · exact h.ready.repeatClear
  exact step_scan_legacy1 s _ h pre 0xB6 _ hpre ⟨by decide, by decide⟩ (by omega) hcode hlow'
    hdecode ((hmode (pre.length + 3 + am.tail.length + 1)).of_cs_lma_eq rfl rfl)

irq_rule Kernel.Proofs.Direct.UserStepBus.Extend.movzx_r32_m8_step_of_read

omit events in
theorem movzx_r32_m16_form_of_read [Bindings] {asz : Int} (s t : X86.State σ)
    (ip : BitVec 64)
    (ctx : Instruction_Context)
    (mod : BitVec 2) (reg rm : BitVec 3)
    (hosz : ctx.osz_prefix_present = false) (hw : ctx.rex_w = 0)
    (haddr : ctx.address_size = asz) (hlock : ctx.lock_prefix_present = false)
    (off next addr : BitVec 64) (seg : Segment) (isRip : Bool) {baseUsesRsp : Bool}
    (hea : (Effective_Address asz ctx mod rm 1 ip).run s =
      (.ok (off, seg, next, isRip, baseUsesRsp), t))
    (hrip : Handle_RIP_Relative_Address asz isRip off next = .ok addr)
    (v : BitVec 16)
    (hread : (Logical_Mem_Read seg addr 16 .Memory_Read .Normal_Alignment false).run t =
      (.ok v, dataAccess t "load"))
    (hmode : In64BitMode t) :
    (X86.Instructions.MOVZX_GPR32_MEMw_0 ip ctx mod reg rm).run s =
      let dst : Operand 32 := .reg (gprNumber ctx.rex_r4 ctx.rex_r3 reg)
      (.ok (), writeResult (dataAccess t "load") dst
        (movzxSpec 32 v) next) := by
  have hcontext :
      {ctx with
        osz_prefix_present := false, rex_w := 0, address_size := asz,
        lock_prefix_present := false} = ctx := by
    cases ctx
    simp_all
  rw [← hcontext]
  unfold X86.Instructions.MOVZX_GPR32_MEMw_0
  simp only [writeResult, Operand.write_reg32]
  refine (specM_bind_run _ _ hea).trans ?_
  refine (specM_bind_run _ _ (s := t) (value := addr) (by rw [hrip]; rfl)).trans ?_
  spec_run [
    Logical_Mem_Read => hread,
    liftM => movzx_operation_of_sizes _ 16 32 (by decide) (by decide) _,
    Write_GPR => writeGPR32_run _ _ _ (hmode.of_cs_lma_eq rfl rfl)]

theorem movzx_r32_m16_step_of_read [Bindings] [MemoryModel σ] (s : X86.State σ) (h : ReadyToStep s)
    (pre : List UInt8)
    (hpre : ∀ p ∈ pre, ScanPrefix p) (hlen : pre.length ≤ 7)
    (hosz : (scanContext s.DS (PrefixSegments.ofState s) pre).osz_prefix_present = false)
    (hw : (scanContext s.DS (PrefixSegments.ofState s) pre).rex_w = 0)
    (haddr : (scanContext s.DS (PrefixSegments.ofState s) pre).address_size = 64)
    (hrex2 : (scanContext s.DS (PrefixSegments.ofState s) pre).rex2_prefix_present = false)
    (hlock : (scanContext s.DS (PrefixSegments.ofState s) pre).lock_prefix_present = false)
    (reg : BitVec 3) (am : AddrMode) (hv : am.Valid)
    (hctx : SegAddrContext (scanContext s.DS (PrefixSegments.ofState s) pre) am)
    (hcode : BytesAt s s.RIP (pre ++ 0x0F :: 0xB7 :: am.modrm reg :: am.tail))
    (hlow : s.RIP.toNat + (pre.length + 3 + am.tail.length) ≤ memoryLimit σ)
    (v : BitVec 16)
    (hread : (Logical_Mem_Read
        (effSegment (scanContext s.DS (PrefixSegments.ofState s) pre)
          (if am.isStack = true then s.SS else s.DS))
        (am.addrAt s (pre.length + 3 + am.tail.length)) 16 .Memory_Read .Normal_Alignment
        false).run (afterFetches (beforeFetch s) (pre.length + 3 + am.tail.length + 1)) =
      (.ok v, dataAccess (afterFetches (beforeFetch s) (pre.length + 3 + am.tail.length + 1))
        "load")) :
    let ctx := scanContext s.DS (PrefixSegments.ofState s) pre
    let dst : Operand 32 := .reg (gprNumber ctx.rex_r4 ctx.rex_r3 reg)
    X86.Machine.step s translation events = some (.next (afterStep s (pre.length + 3 + am.tail.length) fun t =>
      writeResult (dataAccess t "load") dst
        (movzxSpec 32 v)
        (BitVec.add s.RIP (BitVec.ofNat 64 (pre.length + 3 + am.tail.length))))) := by
  intro ctx dst
  have hlen' : (pre ++ 0x0F :: 0xB7 :: am.modrm reg :: am.tail).length =
      pre.length + 3 + am.tail.length := by simp; omega
  have hlow' : s.RIP.toNat +
      (pre ++ 0x0F :: 0xB7 :: am.modrm reg :: am.tail).length ≤ memoryLimit σ := by
    rw [hlen']; exact hlow
  have h5 := am.tail_length_le
  have hmode (k : Nat) : In64BitMode (afterFetches (beforeFetch s) k) :=
    in64BitMode_of_flatCode64 h.cpu.cs h.cpu.efer.lma
  have hrip := handleRIPRelativeAddress_addrMode_run am (beforeFetch s)
    (BitVec.add s.RIP (BitVec.ofNat 64 (pre.length + 3 + am.tail.length)))
  rw [AddrMode.addr_of_gpr rfl] at hrip
  have hdecode := decodeLegacy1_run_of_B7_memory32 s h _ hrex2 hosz hw (am.modrm reg)
    (by rw [AddrMode.modrmMod_modrm]; exact am.mod_ne_three) _ (pre.length + 1) (by omega)
    (getElem?_pre_esc_op _ _ _ _) (getElem?_pre_esc_modrm _ _ _ _) hcode hlow'
  simp only [AddrMode.modrmMod_modrm, AddrMode.modrmReg_modrm, AddrMode.modrmRm_modrm] at hdecode
  have hcode2 : BytesAt s s.RIP
      ((pre ++ [(0x0F : UInt8)]) ++ 0xB7 :: am.modrm reg :: (am.tail ++ [])) := by
    simpa using hcode
  have hlow2 : s.RIP.toNat +
      ((pre ++ [(0x0F : UInt8)]) ++ 0xB7 :: am.modrm reg :: (am.tail ++ [])).length ≤ memoryLimit σ := by
    simp only [List.length_append, List.length_cons, List.length_nil]; omega
  have hea := memAlu_ea_seg_data s h (pre ++ [0x0F]) 0xB7 reg am hv [] _ hctx hcode2 hlow2
    (by simp; omega)
  rw [show (pre ++ [(0x0F : UInt8)]).length = pre.length + 1 by simp,
    show pre.length + 1 + 2 + am.tail.length = pre.length + 3 + am.tail.length by omega,
    show pre.length + 1 + 3 + am.tail.length = pre.length + 3 + am.tail.length + 1 by omega] at hea
  rw [movzx_r32_m16_form_of_read _ _ _ _ _ _ _ hosz hw haddr hlock _ _ _ _ _ hea hrip v hread (hmode _)]
    at hdecode
  apply eq_of_finishDecoded (fun t : X86.State σ => some (StepResult.next (finishStep t)))
  · exact h.ready.repeatClear
  exact step_scan_legacy1 s _ h pre 0xB7 _ hpre ⟨by decide, by decide⟩ (by omega) hcode hlow'
    hdecode ((hmode (pre.length + 3 + am.tail.length + 1)).of_cs_lma_eq rfl rfl)

irq_rule Kernel.Proofs.Direct.UserStepBus.Extend.movzx_r32_m16_step_of_read

omit events in
theorem movsx_r32_m8_form_of_read [Bindings] {asz : Int} (s t : X86.State σ)
    (ip : BitVec 64)
    (ctx : Instruction_Context)
    (mod : BitVec 2) (reg rm : BitVec 3)
    (hsize : ctx.operand_size = 32)
    (haddr : ctx.address_size = asz) (hlock : ctx.lock_prefix_present = false)
    (off next addr : BitVec 64) (seg : Segment) (isRip : Bool) {baseUsesRsp : Bool}
    (hea : (Effective_Address asz ctx mod rm 1 ip).run s =
      (.ok (off, seg, next, isRip, baseUsesRsp), t))
    (hrip : Handle_RIP_Relative_Address asz isRip off next = .ok addr)
    (v : BitVec 8)
    (hread : (Logical_Mem_Read seg addr 8 .Memory_Read .Normal_Alignment false).run t =
      (.ok v, dataAccess t "load"))
    (hmode : In64BitMode t) :
    (X86.Instructions.MOVSX_GPRv_MEMb_1 ip ctx mod reg rm).run s =
      let dst : Operand 32 := .reg (gprNumber ctx.rex_r4 ctx.rex_r3 reg)
      (.ok (), writeResult (dataAccess t "load") dst
        (movsxSpec 32 v) next) := by
  have hcontext :
      {ctx with
        operand_size := 32, address_size := asz,
        lock_prefix_present := false} = ctx := by
    cases ctx
    simp_all
  rw [← hcontext]
  unfold X86.Instructions.MOVSX_GPRv_MEMb_1
  simp only [writeResult, Operand.write_reg32]
  refine (specM_bind_run _ _ hea).trans ?_
  refine (specM_bind_run _ _ (s := t) (value := addr) (by rw [hrip]; rfl)).trans ?_
  spec_run [
    Logical_Mem_Read => hread,
    liftM => movsx_operation _ 8 32 (by decide) (by decide) (by decide) _,
    Write_GPR => writeGPR32_run _ _ _ (hmode.of_cs_lma_eq rfl rfl)]

theorem movsx_r32_m8_step_of_read [Bindings] [MemoryModel σ] (s : X86.State σ) (h : ReadyToStep s)
    (pre : List UInt8)
    (hpre : ∀ p ∈ pre, ScanPrefix p) (hlen : pre.length ≤ 7)
    (hsize : (scanContext s.DS (PrefixSegments.ofState s) pre).operand_size = 32)
    (haddr : (scanContext s.DS (PrefixSegments.ofState s) pre).address_size = 64)
    (hrex2 : (scanContext s.DS (PrefixSegments.ofState s) pre).rex2_prefix_present = false)
    (hlock : (scanContext s.DS (PrefixSegments.ofState s) pre).lock_prefix_present = false)
    (reg : BitVec 3) (am : AddrMode) (hv : am.Valid)
    (hctx : SegAddrContext (scanContext s.DS (PrefixSegments.ofState s) pre) am)
    (hcode : BytesAt s s.RIP (pre ++ 0x0F :: 0xBE :: am.modrm reg :: am.tail))
    (hlow : s.RIP.toNat + (pre.length + 3 + am.tail.length) ≤ memoryLimit σ)
    (v : BitVec 8)
    (hread : (Logical_Mem_Read
        (effSegment (scanContext s.DS (PrefixSegments.ofState s) pre)
          (if am.isStack = true then s.SS else s.DS))
        (am.addrAt s (pre.length + 3 + am.tail.length)) 8 .Memory_Read .Normal_Alignment
        false).run (afterFetches (beforeFetch s) (pre.length + 3 + am.tail.length + 1)) =
      (.ok v, dataAccess (afterFetches (beforeFetch s) (pre.length + 3 + am.tail.length + 1))
        "load")) :
    let ctx := scanContext s.DS (PrefixSegments.ofState s) pre
    let dst : Operand 32 := .reg (gprNumber ctx.rex_r4 ctx.rex_r3 reg)
    X86.Machine.step s translation events = some (.next (afterStep s (pre.length + 3 + am.tail.length) fun t =>
      writeResult (dataAccess t "load") dst
        (movsxSpec 32 v)
        (BitVec.add s.RIP (BitVec.ofNat 64 (pre.length + 3 + am.tail.length))))) := by
  intro ctx dst
  have hlen' : (pre ++ 0x0F :: 0xBE :: am.modrm reg :: am.tail).length =
      pre.length + 3 + am.tail.length := by simp; omega
  have hlow' : s.RIP.toNat +
      (pre ++ 0x0F :: 0xBE :: am.modrm reg :: am.tail).length ≤ memoryLimit σ := by
    rw [hlen']; exact hlow
  have h5 := am.tail_length_le
  have hmode (k : Nat) : In64BitMode (afterFetches (beforeFetch s) k) :=
    in64BitMode_of_flatCode64 h.cpu.cs h.cpu.efer.lma
  have hrip := handleRIPRelativeAddress_addrMode_run am (beforeFetch s)
    (BitVec.add s.RIP (BitVec.ofNat 64 (pre.length + 3 + am.tail.length)))
  rw [AddrMode.addr_of_gpr rfl] at hrip
  have hdecode := decodeLegacy1_run_of_BE_memory s h _ hrex2 (am.modrm reg)
    (by rw [AddrMode.modrmMod_modrm]; exact am.mod_ne_three) _ (pre.length + 1) (by omega)
    (getElem?_pre_esc_op _ _ _ _) (getElem?_pre_esc_modrm _ _ _ _) hcode hlow'
  simp only [AddrMode.modrmMod_modrm, AddrMode.modrmReg_modrm, AddrMode.modrmRm_modrm] at hdecode
  have hcode2 : BytesAt s s.RIP
      ((pre ++ [(0x0F : UInt8)]) ++ 0xBE :: am.modrm reg :: (am.tail ++ [])) := by
    simpa using hcode
  have hlow2 : s.RIP.toNat +
      ((pre ++ [(0x0F : UInt8)]) ++ 0xBE :: am.modrm reg :: (am.tail ++ [])).length ≤ memoryLimit σ := by
    simp only [List.length_append, List.length_cons, List.length_nil]; omega
  have hea := memAlu_ea_seg_data s h (pre ++ [0x0F]) 0xBE reg am hv [] _ hctx hcode2 hlow2
    (by simp; omega)
  rw [show (pre ++ [(0x0F : UInt8)]).length = pre.length + 1 by simp,
    show pre.length + 1 + 2 + am.tail.length = pre.length + 3 + am.tail.length by omega,
    show pre.length + 1 + 3 + am.tail.length = pre.length + 3 + am.tail.length + 1 by omega] at hea
  rw [movsx_r32_m8_form_of_read _ _ _ _ _ _ _ hsize haddr hlock _ _ _ _ _ hea hrip v hread (hmode _)]
    at hdecode
  apply eq_of_finishDecoded (fun t : X86.State σ => some (StepResult.next (finishStep t)))
  · exact h.ready.repeatClear
  exact step_scan_legacy1 s _ h pre 0xBE _ hpre ⟨by decide, by decide⟩ (by omega) hcode hlow'
    hdecode ((hmode (pre.length + 3 + am.tail.length + 1)).of_cs_lma_eq rfl rfl)

irq_rule Kernel.Proofs.Direct.UserStepBus.Extend.movsx_r32_m8_step_of_read

omit events in
theorem movsxd_r64_m32_form_of_read [Bindings] {asz : Int} (s t : X86.State σ)
    (ip : BitVec 64)
    (ctx : Instruction_Context)
    (mod : BitVec 2) (reg rm : BitVec 3)
    (hw : ctx.rex_w = 1)
    (haddr : ctx.address_size = asz) (hlock : ctx.lock_prefix_present = false)
    (off next addr : BitVec 64) (seg : Segment) (isRip : Bool) {baseUsesRsp : Bool}
    (hea : (Effective_Address asz ctx mod rm 1 ip).run s =
      (.ok (off, seg, next, isRip, baseUsesRsp), t))
    (hrip : Handle_RIP_Relative_Address asz isRip off next = .ok addr)
    (v : BitVec 32)
    (hread : (Logical_Mem_Read seg addr 32 .Memory_Read .Normal_Alignment false).run t =
      (.ok v, dataAccess t "load"))
    (hmode : In64BitMode t) :
    (X86.Instructions.MOVSXD_GPR64_MEMd_0 ip ctx mod reg rm).run s =
      let dst : Operand 64 := .reg (gprNumber ctx.rex_r4 ctx.rex_r3 reg)
      (.ok (), writeResult (dataAccess t "load") dst
        (movsxdSpec 64 v) next) := by
  have hcontext :
      {ctx with
        rex_w := 1, address_size := asz,
        lock_prefix_present := false} = ctx := by
    cases ctx
    simp_all
  rw [← hcontext]
  unfold X86.Instructions.MOVSXD_GPR64_MEMd_0
  simp only [writeResult, Operand.write_reg64]
  refine (specM_bind_run _ _ hea).trans ?_
  refine (specM_bind_run _ _ (s := t) (value := addr) (by rw [hrip]; rfl)).trans ?_
  spec_run [
    Logical_Mem_Read => hread,
    liftM => movsxd_operation _ 32 64 (by decide) _,
    Write_GPR => writeGPR64_run _ _ _ (hmode.of_cs_lma_eq rfl rfl)]

theorem movsxd_r64_m32_step_of_read [Bindings] [MemoryModel σ] (s : X86.State σ) (h : ReadyToStep s)
    (pre : List UInt8)
    (hpre : ∀ p ∈ pre, ScanPrefix p) (hlen : pre.length ≤ 8)
    (hw : (scanContext s.DS (PrefixSegments.ofState s) pre).rex_w = 1)
    (haddr : (scanContext s.DS (PrefixSegments.ofState s) pre).address_size = 64)
    (hrex2 : (scanContext s.DS (PrefixSegments.ofState s) pre).rex2_prefix_present = false)
    (hlock : (scanContext s.DS (PrefixSegments.ofState s) pre).lock_prefix_present = false)
    (reg : BitVec 3) (am : AddrMode) (hv : am.Valid)
    (hctx : SegAddrContext (scanContext s.DS (PrefixSegments.ofState s) pre) am)
    (hcode : BytesAt s s.RIP (pre ++ 0x63 :: am.modrm reg :: am.tail))
    (hlow : s.RIP.toNat + (pre.length + 2 + am.tail.length) ≤ memoryLimit σ)
    (v : BitVec 32)
    (hread : (Logical_Mem_Read
        (effSegment (scanContext s.DS (PrefixSegments.ofState s) pre)
          (if am.isStack = true then s.SS else s.DS))
        (am.addrAt s (pre.length + 2 + am.tail.length)) 32 .Memory_Read .Normal_Alignment
        false).run (afterFetches (beforeFetch s) (pre.length + 2 + am.tail.length + 1)) =
      (.ok v, dataAccess (afterFetches (beforeFetch s) (pre.length + 2 + am.tail.length + 1))
        "load")) :
    let ctx := scanContext s.DS (PrefixSegments.ofState s) pre
    let dst : Operand 64 := .reg (gprNumber ctx.rex_r4 ctx.rex_r3 reg)
    X86.Machine.step s translation events = some (.next (afterStep s (pre.length + 2 + am.tail.length) fun t =>
      writeResult (dataAccess t "load") dst
        (movsxdSpec 64 v)
        (BitVec.add s.RIP (BitVec.ofNat 64 (pre.length + 2 + am.tail.length))))) := by
  intro ctx dst
  have hlen' : (pre ++ 0x63 :: am.modrm reg :: am.tail).length =
      pre.length + 2 + am.tail.length := by simp; omega
  have hlow' : s.RIP.toNat +
      (pre ++ 0x63 :: am.modrm reg :: am.tail).length ≤ memoryLimit σ := by
    rw [hlen']; exact hlow
  have h5 := am.tail_length_le
  have hmode (k : Nat) : In64BitMode (afterFetches (beforeFetch s) k) :=
    in64BitMode_of_flatCode64 h.cpu.cs h.cpu.efer.lma
  have hrip := handleRIPRelativeAddress_addrMode_run am (beforeFetch s)
    (BitVec.add s.RIP (BitVec.ofNat 64 (pre.length + 2 + am.tail.length)))
  rw [AddrMode.addr_of_gpr rfl] at hrip
  have hdecode := decodeLegacy0_run_of_63_memory64 s h _ hrex2 hw (am.modrm reg)
    (by rw [AddrMode.modrmMod_modrm]; exact am.mod_ne_three) _ pre.length (by omega)
    (getElem?_pre_op _ _ _ _) (getElem?_pre_modrm _ _ _ _) hcode hlow'
  simp only [AddrMode.modrmMod_modrm, AddrMode.modrmReg_modrm, AddrMode.modrmRm_modrm] at hdecode
  have hcode2 : BytesAt s s.RIP
      (pre ++ 0x63 :: am.modrm reg :: (am.tail ++ [])) := by
    simpa using hcode
  have hlow2 : s.RIP.toNat +
      (pre ++ 0x63 :: am.modrm reg :: (am.tail ++ [])).length ≤ memoryLimit σ := by
    simp only [List.length_append, List.length_cons, List.length_nil]; omega
  have hea := memAlu_ea_seg_data s h pre 0x63 reg am hv [] _ hctx hcode2 hlow2 (by omega)
  rw [show pre.length + 3 + am.tail.length = pre.length + 2 + am.tail.length + 1 by omega] at hea
  rw [movsxd_r64_m32_form_of_read _ _ _ _ _ _ _ hw haddr hlock _ _ _ _ _ hea hrip v hread (hmode _)]
    at hdecode
  apply eq_of_finishDecoded (fun t : X86.State σ => some (StepResult.next (finishStep t)))
  · exact h.ready.repeatClear
  exact step_scan_legacy0 s _ h pre 0x63 _ hpre
    (legacyOpcode_of_check _ ⟨by decide, by decide⟩) (by omega) hcode hlow' hdecode
    ((hmode (pre.length + 2 + am.tail.length + 1)).of_cs_lma_eq rfl rfl)

irq_rule Kernel.Proofs.Direct.UserStepBus.Extend.movsxd_r64_m32_step_of_read

end Kernel.Proofs.Direct.UserStepBus.Extend
