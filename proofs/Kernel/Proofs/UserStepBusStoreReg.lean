import Kernel.Proofs.UserStepBusStoreRule
import X86Proofs.Instructions.Mov.Generated.MR.Step

namespace Kernel.Proofs.Direct.UserStepBus
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Machine (AddressSpace)
open X86.UserProcess (codeRange)
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

section Step
variable {σ : Type} [PhysicalMemory σ]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ]

omit events in
theorem mov89_form_of_write [Bindings] (s t u : X86.State σ) (ip : BitVec 64)
    (ctx : Instruction_Context) (mod : BitVec 2) (reg rm : BitVec 3)
    (n : Nat) (hn : n = 16 ∨ n = 32) (hsize : ctx.operand_size = n)
    (haddr : ctx.address_size = 64) (hlock : ctx.lock_prefix_present = false)
    (off next addr : BitVec 64) (seg : Segment) (isRip : Bool) {baseUsesRsp : Bool}
    (hea : (Effective_Address 64 ctx mod rm 1 ip).run s =
      (.ok (off, seg, next, isRip, baseUsesRsp), t))
    (hrip : Handle_RIP_Relative_Address 64 isRip off next = .ok addr)
    (hmode : In64BitMode t)
    (hwrite : (Logical_Mem_Write (size := n) seg addr
        ((Operand.reg (gprNumber ctx.rex_r4 ctx.rex_r3 reg) : Operand n).read t)
        .Normal_Alignment false false .Memory_Type_Unknown false).run (withNextIP t next) =
      (.ok (), u)) :
    (X86.Instructions.MOV_MEMv_GPRv_1 ip ctx mod reg rm).run s = (.ok (), u) := by
  rcases hn with rfl | rfl
  · have hcontext :
        {ctx with operand_size := 16, address_size := 64, lock_prefix_present := false} = ctx := by
      cases ctx
      simp_all
    rw [← hcontext]
    unfold X86.Instructions.MOV_MEMv_GPRv_1
    refine (specM_bind_run _ _ hea).trans ?_
    repeat spec_bind_rfl
    spec_bind_with (readGPR16_run _ _ hmode)
    refine (specM_bind_run _ _ (s := t) (value := addr) (by rw [hrip]; rfl)).trans ?_
    spec_run [Logical_Mem_Write => hwrite]
  · have hcontext :
        {ctx with operand_size := 32, address_size := 64, lock_prefix_present := false} = ctx := by
      cases ctx
      simp_all
    rw [← hcontext]
    unfold X86.Instructions.MOV_MEMv_GPRv_1
    refine (specM_bind_run _ _ hea).trans ?_
    repeat spec_bind_rfl
    spec_bind_with (readGPR32_run _ _ hmode)
    refine (specM_bind_run _ _ (s := t) (value := addr) (by rw [hrip]; rfl)).trans ?_
    spec_run [Logical_Mem_Write => hwrite]

theorem mov89_step_of_write [Bindings] [MemoryModel σ] (s : X86.State σ)
    (h : ReadyToStep s) (pre : List UInt8)
    (hpre : ∀ p ∈ pre, ScanPrefix p) (hlen : pre.length ≤ 8)
    (ctx : Instruction_Context) (scan : scanContext s.DS (PrefixSegments.ofState s) pre = ctx)
    (n : Nat) (hn : n = 16 ∨ n = 32) (hsize : ctx.operand_size = n)
    (haddr : ctx.address_size = 64) (hrex2 : ctx.rex2_prefix_present = false)
    (hlock : ctx.lock_prefix_present = false) (hseg : ctx.seg_prefix_present = false)
    (reg : BitVec 3) (am : AddrMode) (hv : am.Valid) (hctx : SegAddrContext ctx am)
    (hcode : BytesAt s s.RIP (pre ++ 0x89 :: am.modrm reg :: am.tail))
    (hlow : s.RIP.toNat + (pre.length + 2 + am.tail.length) ≤ memoryLimit σ)
    (u : X86.State σ)
    (hwrite : StoreWrite s am (pre.length + 2 + am.tail.length)
      ((Operand.reg (gprNumber ctx.rex_r4 ctx.rex_r3 reg) : Operand n).read s) u)
    (hrep : u.Repeat_String_Operation = false) (hcs : u.CS = s.CS)
    (hlma : u.IA32_EFER.LMA = s.IA32_EFER.LMA) :
    X86.Machine.step s translation events = some (.next (finishStep u)) := by
  subst ctx
  have hlow' : s.RIP.toNat +
      (pre ++ 0x89 :: am.modrm reg :: am.tail).length ≤ memoryLimit σ := by
    simp only [List.length_append, List.length_cons]; omega
  have h5 := am.tail_length_le
  have hmode (k : Nat) : In64BitMode (afterFetches (beforeFetch s) k) :=
    in64BitMode_of_flatCode64 h.cpu.cs h.cpu.efer.lma
  have hrip := handleRIPRelativeAddress_addrMode_run am (beforeFetch s)
    (BitVec.add s.RIP (BitVec.ofNat 64 (pre.length + 2 + am.tail.length)))
  rw [AddrMode.addr_of_gpr rfl] at hrip
  have hdecode := decodeLegacy0_run_of_89_memory s h _ hrex2 (am.modrm reg)
    (by rw [AddrMode.modrmMod_modrm]; exact am.mod_ne_three) _ pre.length (by omega)
    (getElem?_pre_op _ _ _ _) (getElem?_pre_modrm _ _ _ _) hcode hlow'
  simp only [AddrMode.modrmMod_modrm, AddrMode.modrmReg_modrm, AddrMode.modrmRm_modrm] at hdecode
  have hea := memAlu_ea_seg_data s h pre 0x89 reg am hv [] _ hctx
    (by simpa using hcode) (by simp; omega) (by omega)
  rw [show pre.length + 3 + am.tail.length = pre.length + 2 + am.tail.length + 1 by omega,
      effSegment_of_not hseg] at hea
  rw [mov89_form_of_write _ _ u _ _ _ _ _ n hn hsize haddr hlock _ _ _ _ _ hea hrip (hmode _)
    (by simp only [Operand.read_afterFetches, Operand.read_beforeFetch]; exact hwrite)] at hdecode
  apply eq_of_finishDecoded (fun t : X86.State σ => some (StepResult.next (finishStep t)))
  · exact hrep
  exact step_scan_legacy0 s _ h pre 0x89 _ hpre
    (legacyOpcode_of_check _ ⟨by decide, by decide⟩) (by omega) hcode hlow' hdecode
    ((hmode 0).of_cs_lma_eq hcs hlma)
end Step

irq_rule Kernel.Proofs.Direct.UserStepBus.mov89_step_of_write

variable {live : JobChannel.Startup.Window.Present} {i : Fin 16}

theorem mov_m32_r32_low [inst : Bindings] (s : BusCpu) (A : AddressSpace)
    (reg : BitVec 3) (am : AddrMode) (hv : am.Valid)
      (hx : am.rexX = 0) (hb : am.rexB = 0) :
    StoreForm live i s A (0x89 :: am.modrm reg :: am.tail) am (2 + am.tail.length)
      ((Operand.reg (gprNumber 0 0 reg) : Operand 32).read s) := by
  letI := userFetchModel live i
  have := am.tail_length_le
  refine storeForm_of_write (by unfold UserAccess.Width; decide) (by simp; omega) (by omega) (by omega) ?_
  intro h hc low u write
  exact IRQ.Library.Kernel.Proofs.Direct.UserStepBus.mov89_step_of_write s h
    [] (by simp) (by decide) _ rfl 32 (.inr rfl) rfl
    rfl rfl rfl rfl reg am hv (AddrContext.legacy _ am hx hb).toSeg hc low u write

theorem mov_m16_r16 [inst : Bindings] (s : BusCpu) (A : AddressSpace)
    (reg : BitVec 3) (am : AddrMode) (hv : am.Valid)
      (hx : am.rexX = 0) (hb : am.rexB = 0) :
    StoreForm live i s A (0x66 :: 0x89 :: am.modrm reg :: am.tail) am (3 + am.tail.length)
      ((Operand.reg (gprNumber 0 0 reg) : Operand 16).read s) := by
  letI := userFetchModel live i
  have := am.tail_length_le
  refine storeForm_of_write (by unfold UserAccess.Width; decide) (by simp; omega) (by omega) (by omega) ?_
  intro h hc low u write
  exact IRQ.Library.Kernel.Proofs.Direct.UserStepBus.mov89_step_of_write s h
    [0x66] (by simpa using scanPrefix_66) (by decide) _ rfl 16 (.inl rfl) rfl
    rfl rfl rfl rfl reg am hv (AddrContext.osz _ am hx hb).toSeg hc low u write

theorem mov_m16_r16_rex [inst : Bindings] (s : BusCpu) (A : AddressSpace)
    (rex : UInt8) (hr : RexNoWPrefix rex.toBitVec) (reg : BitVec 3) (am : AddrMode) (hv : am.Valid)
      (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) :
    StoreForm live i s A (0x66 :: rex :: 0x89 :: am.modrm reg :: am.tail) am (4 + am.tail.length)
      ((Operand.reg (gprNumber 0 (rexR rex.toBitVec) reg) : Operand 16).read s) := by
  letI := userFetchModel live i
  have := am.tail_length_le
  refine storeForm_of_write (by unfold UserAccess.Width; decide) (by simp; omega) (by omega) (by omega) ?_
  intro h hc low u write
  exact IRQ.Library.Kernel.Proofs.Direct.UserStepBus.mov89_step_of_write s h
    [0x66, rex] (by simp [scanPrefix_66, hr.rexPrefix.scanPrefix]) (by simp)
    _ (scanContext_66_rex _ _ hr.rexPrefix) 16 (.inl rfl) (hr.operand_size_osz s.DS)
    rfl rfl rfl rfl reg am hv (AddrContext.oszRex _ _ am hx hb).toSeg hc low u write

theorem mov_m32_r32 [inst : Bindings] (s : BusCpu) (A : AddressSpace)
    (rex : UInt8) (hr : RexNoWPrefix rex.toBitVec) (reg : BitVec 3) (am : AddrMode) (hv : am.Valid)
      (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) :
    StoreForm live i s A (rex :: 0x89 :: am.modrm reg :: am.tail) am (3 + am.tail.length)
      ((Operand.reg (gprNumber 0 (rexR rex.toBitVec) reg) : Operand 32).read s) := by
  letI := userFetchModel live i
  have := am.tail_length_le
  refine storeForm_of_write (by unfold UserAccess.Width; decide) (by simp; omega) (by omega) (by omega) ?_
  intro h hc low u write
  exact IRQ.Library.Kernel.Proofs.Direct.UserStepBus.mov89_step_of_write s h
    [rex] (by simpa using hr.rexPrefix.scanPrefix) (by simp)
    _ (scanContext_rex _ _ hr.rexPrefix) 32 (.inr rfl) (hr.operand_size s.DS)
    rfl rfl rfl rfl reg am hv (AddrContext.rex _ _ am hx hb).toSeg hc low u write

end Kernel.Proofs.Direct.UserStepBus
