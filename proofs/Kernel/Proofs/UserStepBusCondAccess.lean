import Kernel.Proofs.UserStepBusMovLoadAny
import Kernel.Proofs.UserStepBusStore
import X86Proofs.Instructions.Cmov.Generated.RM.Step
import X86Proofs.Instructions.Setcc.Generated.M8.Step

namespace Kernel.Proofs.Direct.UserStepBus
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open X86.UserProcess (codeRange)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

section
variable {σ : Type} [PhysicalMemory σ]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ]

omit events in
theorem cmovFormOfRead [Bindings] {asz : Int} (s t : X86.State σ)
    (ip : BitVec 64)
    (ctx : Instruction_Context) (mod : BitVec 2) (reg rm : BitVec 3) (op : BitVec 8)
    (n : Nat) (hn : n = 64 ∨ n = 32) (hsize : ctx.operand_size = n)
    (haddr : ctx.address_size = asz) (hlock : ctx.lock_prefix_present = false)
    (off next addr : BitVec 64) (seg : Segment) (isRip : Bool) {baseUsesRsp : Bool}
    (hea : (Effective_Address asz ctx mod rm 1 ip).run s =
      (.ok (off, seg, next, isRip, baseUsesRsp), t))
    (hrip : Handle_RIP_Relative_Address asz isRip off next = .ok addr)
    (v : BitVec n)
    (hread : (Logical_Mem_Read seg addr n .Memory_Read .Normal_Alignment false).run t =
      (.ok v, dataAccess t "load"))
    (hmode : In64BitMode t) :
    (X86.Instructions.CMOVO_GPRv_MEMv ip ctx mod reg rm op).run s =
      let dst : Operand n := .reg (gprNumber ctx.rex_r4 ctx.rex_r3 reg)
      (.ok (), writeResult (dataAccess t "load") dst
        (cmovSpec (condHolds (op.extractLsb' 0 4) (StatusFlags.ofRFLAGS t.RFLAGS))
          (dst.read t) v) next) := by
  rcases hn with rfl | rfl
  · have hcontext :
        {ctx with operand_size := 64, address_size := asz, lock_prefix_present := false} = ctx := by
      cases ctx
      simp_all
    rw [← hcontext]
    unfold X86.Instructions.CMOVO_GPRv_MEMv
    simp only [Operand.read_reg64, writeResult, Operand.write_reg64]
    refine (specM_bind_run _ _ hea).trans ?_
    spec_bind_with (readGPR64_run _ _ hmode)
    refine (specM_bind_run _ _ (s := t) (value := addr) (by rw [hrip]; rfl)).trans ?_
    spec_run [
      Logical_Mem_Read => hread,
      X86.Instructions.Operations.CMOVcc => cmov_operation _ 64 (by decide) _ _ _,
      Write_GPR => writeGPR64_run _ _ _ (hmode.of_cs_lma_eq rfl rfl)]
  · have hcontext :
        {ctx with operand_size := 32, address_size := asz, lock_prefix_present := false} = ctx := by
      cases ctx
      simp_all
    rw [← hcontext]
    unfold X86.Instructions.CMOVO_GPRv_MEMv
    simp only [Operand.read_reg32, writeResult, Operand.write_reg32]
    refine (specM_bind_run _ _ hea).trans ?_
    spec_bind_with (readGPR32_run _ _ hmode)
    refine (specM_bind_run _ _ (s := t) (value := addr) (by rw [hrip]; rfl)).trans ?_
    spec_run [
      Logical_Mem_Read => hread,
      X86.Instructions.Operations.CMOVcc => cmov_operation _ 32 (by decide) _ _ _,
      Write_GPR => writeGPR32_run _ _ _ (hmode.of_cs_lma_eq rfl rfl)]

theorem cmovStepOfRead [Bindings] [MemoryModel σ] (s : X86.State σ)
    (h : ReadyToStep s) (pre : List UInt8)
    (hpre : ∀ p ∈ pre, ScanPrefix p) (hlen : pre.length ≤ 7)
    (n : Nat) (hn : n = 64 ∨ n = 32)
    (hsize : (scanContext s.DS (PrefixSegments.ofState s) pre).operand_size = n)
    (haddr : (scanContext s.DS (PrefixSegments.ofState s) pre).address_size = 64)
    (hrex2 : (scanContext s.DS (PrefixSegments.ofState s) pre).rex2_prefix_present = false)
    (hlock : (scanContext s.DS (PrefixSegments.ofState s) pre).lock_prefix_present = false) (cc : BitVec 4)
    (reg : BitVec 3) (am : AddrMode) (hv : am.Valid)
    (hctx : SegAddrContext (scanContext s.DS (PrefixSegments.ofState s) pre) am)
    (hcode : BytesAt s s.RIP (pre ++ 0x0F :: cmovOpcode cc :: am.modrm reg :: am.tail))
    (hlow : s.RIP.toNat + (pre.length + 3 + am.tail.length) ≤ memoryLimit σ)
    (v : BitVec n)
    (hread : (Logical_Mem_Read
        (effSegment (scanContext s.DS (PrefixSegments.ofState s) pre)
          (if am.isStack = true then s.SS else s.DS))
        (am.addrAt s (pre.length + 3 + am.tail.length)) n .Memory_Read .Normal_Alignment
        false).run (afterFetches (beforeFetch s) (pre.length + 3 + am.tail.length + 1)) =
      (.ok v, dataAccess (afterFetches (beforeFetch s) (pre.length + 3 + am.tail.length + 1))
        "load")) :
    let ctx := scanContext s.DS (PrefixSegments.ofState s) pre
    let dst : Operand n := .reg (gprNumber ctx.rex_r4 ctx.rex_r3 reg)
    X86.Machine.step s translation events = some (.next (afterStep s (pre.length + 3 + am.tail.length) fun t =>
      writeResult (dataAccess t "load") dst
        (cmovSpec (condHolds cc (StatusFlags.ofRFLAGS s.RFLAGS)) (dst.read s) v)
        (BitVec.add s.RIP (BitVec.ofNat 64 (pre.length + 3 + am.tail.length))))) := by
  intro ctx dst
  have hlen' : (pre ++ 0x0F :: cmovOpcode cc :: am.modrm reg :: am.tail).length =
      pre.length + 3 + am.tail.length := by simp; omega
  have hlow' : s.RIP.toNat +
      (pre ++ 0x0F :: cmovOpcode cc :: am.modrm reg :: am.tail).length ≤ memoryLimit σ := by
    rw [hlen']; exact hlow
  have h5 := am.tail_length_le
  have hmode (k : Nat) : In64BitMode (afterFetches (beforeFetch s) k) :=
    in64BitMode_of_flatCode64 h.cpu.cs h.cpu.efer.lma
  have hrip := handleRIPRelativeAddress_addrMode_run am (beforeFetch s)
    (BitVec.add s.RIP (BitVec.ofNat 64 (pre.length + 3 + am.tail.length)))
  rw [AddrMode.addr_of_gpr rfl] at hrip
  have hdecode := decodeLegacy1_run_of_cmov_memory s h _ (pre.length + 1) cc (am.modrm reg)
    (by rw [AddrMode.modrmMod_modrm]; exact am.mod_ne_three) hcode hlow'
    (getElem?_pre_esc_op _ _ _ _) (getElem?_pre_esc_modrm _ _ _ _) (by omega) _ hrex2
  simp only [AddrMode.modrmMod_modrm, AddrMode.modrmReg_modrm, AddrMode.modrmRm_modrm] at hdecode
  have hcode2 : BytesAt s s.RIP
      ((pre ++ [(0x0F : UInt8)]) ++ cmovOpcode cc :: am.modrm reg :: (am.tail ++ [])) := by
    simpa using hcode
  have hlow2 : s.RIP.toNat +
      ((pre ++ [(0x0F : UInt8)]) ++ cmovOpcode cc :: am.modrm reg :: (am.tail ++ [])).length ≤
      memoryLimit σ := by
    simp only [List.length_append, List.length_cons, List.length_nil]; omega
  have hea := memAlu_ea_seg_data s h (pre ++ [0x0F]) (cmovOpcode cc) reg am hv [] _ hctx hcode2 hlow2
    (by simp; omega)
  rw [show (pre ++ [(0x0F : UInt8)]).length = pre.length + 1 by simp,
    show pre.length + 1 + 2 + am.tail.length = pre.length + 3 + am.tail.length by omega,
    show pre.length + 1 + 3 + am.tail.length = pre.length + 3 + am.tail.length + 1 by omega] at hea
  rw [cmovFormOfRead _ _ _ _ _ _ _ _ n hn hsize haddr hlock _ _ _ _ _ hea hrip
    v hread (hmode _)] at hdecode
  simp only [Operand.read_afterFetches, Operand.read_beforeFetch, afterFetches_RFLAGS,
    beforeFetch_RFLAGS, cmovOpcode_cc] at hdecode
  apply eq_of_finishDecoded (fun t : X86.State σ => some (StepResult.next (finishStep t)))
  · exact h.ready.repeatClear
  exact step_scan_legacy1 s _ h pre (cmovOpcode cc) _ hpre (cmovOpcode_ne cc) (by omega) hcode
    hlow' hdecode ((hmode (pre.length + 3 + am.tail.length + 1)).of_cs_lma_eq rfl rfl)

omit events in
theorem setccFormOfWrite [Bindings] {asz : Int} (s t u : X86.State σ)
    (ip : BitVec 64)
    (ctx : Instruction_Context) (mod : BitVec 2) (rm : BitVec 3) (op : BitVec 8)
    (haddr : ctx.address_size = asz)
    (hlock : ctx.lock_prefix_present = false) (off next addr : BitVec 64) (seg : Segment) (isRip : Bool) {baseUsesRsp : Bool}
    (hea : (Effective_Address asz ctx mod rm 1 ip).run s =
      (.ok (off, seg, next, isRip, baseUsesRsp), t))
    (hrip : Handle_RIP_Relative_Address asz isRip off next = .ok addr)
    (hwrite : (Logical_Mem_Write (size := 8) seg addr
      (setccSpec (condHolds (op.extractLsb' 0 4) (StatusFlags.ofRFLAGS t.RFLAGS)))
      .Normal_Alignment false false .Memory_Type_Unknown false).run (withNextIP t next) =
      (.ok (), u)) :
    (X86.Instructions.SETO_MEMb ip ctx mod rm op).run s = (.ok (), u) := by
  have hcontext : {ctx with address_size := asz, lock_prefix_present := false} = ctx := by
    cases ctx
    simp_all
  rw [← hcontext]
  unfold X86.Instructions.SETO_MEMb
  refine (specM_bind_run _ _ hea).trans ?_
  refine (specM_bind_run _ _ (s := t) (value := addr) (by rw [hrip]; rfl)).trans ?_
  spec_run [
    X86.Instructions.Operations.SETcc => setcc_operation _ _,
    Logical_Mem_Write => hwrite]

theorem setccStepOfWrite [Bindings] [MemoryModel σ] (s : X86.State σ)
    (h : ReadyToStep s) (pre : List UInt8)
    (hpre : ∀ p ∈ pre, ScanPrefix p) (hlen : pre.length ≤ 7)
    (haddr : (scanContext s.DS (PrefixSegments.ofState s) pre).address_size = 64)
    (hrex2 : (scanContext s.DS (PrefixSegments.ofState s) pre).rex2_prefix_present = false)
    (hlock : (scanContext s.DS (PrefixSegments.ofState s) pre).lock_prefix_present = false) (cc : BitVec 4)
    (reg : BitVec 3) (am : AddrMode) (hv : am.Valid)
    (hctx : SegAddrContext (scanContext s.DS (PrefixSegments.ofState s) pre) am)
    (hcode : BytesAt s s.RIP (pre ++ 0x0F :: setccOpcode cc :: am.modrm reg :: am.tail))
    (hlow : s.RIP.toNat + (pre.length + 3 + am.tail.length) ≤ memoryLimit σ)
    (u : X86.State σ)
    (hwrite : (Logical_Mem_Write (size := 8)
        (effSegment (scanContext s.DS (PrefixSegments.ofState s) pre)
          (if am.isStack = true then s.SS else s.DS))
        (am.addrAt s (pre.length + 3 + am.tail.length))
        (setccSpec (condHolds cc (StatusFlags.ofRFLAGS s.RFLAGS)))
        .Normal_Alignment false false .Memory_Type_Unknown false).run
        (withNextIP (afterFetches (beforeFetch s) (pre.length + 3 + am.tail.length + 1))
          (BitVec.add s.RIP (BitVec.ofNat 64 (pre.length + 3 + am.tail.length)))) = (.ok (), u))
    (hrep : u.Repeat_String_Operation = false) (hcs : u.CS = s.CS)
    (hlma : u.IA32_EFER.LMA = s.IA32_EFER.LMA) :
    X86.Machine.step s translation events = some (.next (finishStep u)) := by
  have hlen' : (pre ++ 0x0F :: setccOpcode cc :: am.modrm reg :: am.tail).length =
      pre.length + 3 + am.tail.length := by simp; omega
  have hlow' : s.RIP.toNat +
      (pre ++ 0x0F :: setccOpcode cc :: am.modrm reg :: am.tail).length ≤ memoryLimit σ := by
    rw [hlen']; exact hlow
  have h5 := am.tail_length_le
  have hmode (k : Nat) : In64BitMode (afterFetches (beforeFetch s) k) :=
    in64BitMode_of_flatCode64 h.cpu.cs h.cpu.efer.lma
  have hrip := handleRIPRelativeAddress_addrMode_run am (beforeFetch s)
    (BitVec.add s.RIP (BitVec.ofNat 64 (pre.length + 3 + am.tail.length)))
  have addrEq : am.addr (beforeFetch s)
      (BitVec.add s.RIP (BitVec.ofNat 64 (pre.length + 3 + am.tail.length))) =
      am.addrAt s (pre.length + 3 + am.tail.length) := AddrMode.addr_of_gpr rfl _
  rw [addrEq] at hrip
  have hdecode := decodeLegacy1_run_of_setcc_memory s h _ (pre.length + 1) cc (am.modrm reg)
    (by rw [AddrMode.modrmMod_modrm]; exact am.mod_ne_three) hcode hlow'
    (getElem?_pre_esc_op _ _ _ _) (getElem?_pre_esc_modrm _ _ _ _) (by omega) _ hrex2
  simp only [AddrMode.modrmMod_modrm, AddrMode.modrmRm_modrm] at hdecode
  have hcode2 : BytesAt s s.RIP
      ((pre ++ [(0x0F : UInt8)]) ++ setccOpcode cc :: am.modrm reg :: (am.tail ++ [])) := by
    simpa using hcode
  have hlow2 : s.RIP.toNat +
      ((pre ++ [(0x0F : UInt8)]) ++ setccOpcode cc :: am.modrm reg :: (am.tail ++ [])).length ≤
      memoryLimit σ := by
    simp only [List.length_append, List.length_cons, List.length_nil]; omega
  have hea := memAlu_ea_seg_data s h (pre ++ [0x0F]) (setccOpcode cc) reg am hv [] _ hctx hcode2 hlow2
    (by simp; omega)
  rw [show (pre ++ [(0x0F : UInt8)]).length = pre.length + 1 by simp,
    show pre.length + 1 + 2 + am.tail.length = pre.length + 3 + am.tail.length by omega,
    show pre.length + 1 + 3 + am.tail.length = pre.length + 3 + am.tail.length + 1 by omega] at hea
  rw [setccFormOfWrite _ _ u _ _ _ _ _ haddr hlock _ _ _ _ _ hea hrip
    (by simp only [afterFetches_RFLAGS, beforeFetch_RFLAGS, setccOpcode_cc]; exact hwrite)] at hdecode
  apply eq_of_finishDecoded (fun t : X86.State σ => some (StepResult.next (finishStep t)))
  · exact hrep
  exact step_scan_legacy1 s _ h pre (setccOpcode cc) _ hpre (setccOpcode_ne cc) (by omega) hcode
    hlow' hdecode ((hmode (pre.length + 3 + am.tail.length + 1)).of_cs_lma_eq hcs hlma)

end

irq_rule Kernel.Proofs.Direct.UserStepBus.cmovStepOfRead
irq_rule Kernel.Proofs.Direct.UserStepBus.setccStepOfWrite

end Kernel.Proofs.Direct.UserStepBus
