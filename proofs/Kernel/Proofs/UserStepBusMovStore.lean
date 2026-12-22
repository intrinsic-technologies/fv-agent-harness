import Kernel.Proofs.UserStepBusStore
import Kernel.Proofs.UserStepBusMovLoadBus
import X86Proofs.Instructions.MovStore.Step

namespace Kernel.Proofs.Direct.UserStepBus
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Machine (AddressSpace)
open JobChannel.Startup.Window (IsMapped startVA)
open X86.UserProcess (CodeMap codeRange)
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

section Step
variable {σ : Type} [PhysicalMemory σ]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ]

omit events in
theorem mov_m64_r_form_of_write [Bindings] {asz : Int} (s t u : X86.State σ) (ip : BitVec 64)
    (ctx : Instruction_Context) (mod : BitVec 2) (reg rm : BitVec 3)
    (hsize : ctx.operand_size = 64) (haddr : ctx.address_size = asz)
    (hlock : ctx.lock_prefix_present = false) (off next addr : BitVec 64) (seg : Segment)
    (isRip : Bool) {baseUsesRsp : Bool}
    (hea : (Effective_Address asz ctx mod rm 1 ip).run s =
      (.ok (off, seg, next, isRip, baseUsesRsp), t))
    (hrip : Handle_RIP_Relative_Address asz isRip off next = .ok addr)
    (hmode : In64BitMode t)
    (hwrite : (Logical_Mem_Write (size := 64) seg addr
        ((Operand.reg (gprNumber ctx.rex_r4 ctx.rex_r3 reg) : Operand 64).read t)
        .Normal_Alignment false false .Memory_Type_Unknown false).run (withNextIP t next) =
      (.ok (), u)) :
    (X86.Instructions.MOV_MEMv_GPRv_1 ip ctx mod reg rm).run s = (.ok (), u) := by
  have hcontext :
      {ctx with operand_size := 64, address_size := asz, lock_prefix_present := false} = ctx := by
    cases ctx
    simp_all
  rw [← hcontext]
  unfold X86.Instructions.MOV_MEMv_GPRv_1
  refine (specM_bind_run _ _ hea).trans ?_
  repeat spec_bind_rfl
  spec_bind_with (readGPR64_run _ _ hmode)
  refine (specM_bind_run _ _ (s := t) (value := addr) (by rw [hrip]; rfl)).trans ?_
  spec_run [Logical_Mem_Write => hwrite]

theorem mov_m64_r64_step_of_write [Bindings] [MemoryModel σ] (s : X86.State σ)
    (h : ReadyToStep s) (rex : UInt8) (hrex : RexWPrefix rex.toBitVec) (reg : BitVec 3)
    (am : AddrMode) (hv : am.Valid) (hx : rexX rex.toBitVec = am.rexX)
    (hb : rexB rex.toBitVec = am.rexB)
    (hcode : BytesAt s s.RIP (rex :: 0x89 :: am.modrm reg :: am.tail))
    (hlow : s.RIP.toNat + (3 + am.tail.length) ≤ memoryLimit σ) (u : X86.State σ)
    (hwrite : (Logical_Mem_Write (size := 64)
        (nullDataSegment (if am.isStack = true then s.SS else s.DS))
        (am.addrAt s (3 + am.tail.length))
        ((Operand.reg (gprNumber 0 (rexR rex.toBitVec) reg) : Operand 64).read s)
        .Normal_Alignment false false .Memory_Type_Unknown false).run
        (withNextIP (afterFetches (beforeFetch s) (3 + am.tail.length + 1))
          (BitVec.add s.RIP (BitVec.ofNat 64 (3 + am.tail.length)))) = (.ok (), u))
    (hrep : u.Repeat_String_Operation = false) (hcs : u.CS = s.CS)
    (hlma : u.IA32_EFER.LMA = s.IA32_EFER.LMA) :
    X86.Machine.step s translation events = some (.next (finishStep u)) := by
  have hlow' : s.RIP.toNat + (rex :: 0x89 :: am.modrm reg :: am.tail).length ≤ memoryLimit σ := by
    simp only [List.length_cons]; omega
  have hdecode := decodeLegacy0_run_of_pfx_89_memory s h rex (am.modrm reg)
    (rexContext s.DS rex.toBitVec) rfl
    (by rw [AddrMode.modrmMod_modrm]; exact am.mod_ne_three) am.tail hcode hlow'
  simp only [AddrMode.modrmMod_modrm, AddrMode.modrmReg_modrm, AddrMode.modrmRm_modrm] at hdecode
  have hc : BytesAt (beforeFetch s) (beforeFetch s).RIP (rex :: 0x89 :: am.modrm reg :: am.tail) :=
    hcode
  have hea := effectiveAddress_run_data (beforeFetch s) 4 h.fetchReady am hv
    (rexContext s.DS rex.toBitVec) (AddrContext.rex _ _ am hx hb) hc hlow' 3
    (fun j _ => getElem?_cons3 _ _ _ _ j) (by simp; omega) (by have := am.tail_length_le; omega)
  rw [show 4 + am.tail.length = 3 + am.tail.length + 1 by omega] at hea
  replace hea : (Effective_Address 64 (rexContext s.DS rex.toBitVec) am.mod am.rm 1
      (BitVec.add s.RIP 3#64)).run (afterFetches (beforeFetch s) 4) =
      (.ok (am.offset (beforeFetch s), nullDataSegment (if am.isStack = true then s.SS else s.DS),
        BitVec.add s.RIP (BitVec.ofNat 64 (3 + am.tail.length)), am.isRip, am.baseUsesRsp),
        afterFetches (beforeFetch s) (3 + am.tail.length + 1)) := hea
  let t := afterFetches (beforeFetch s) (3 + am.tail.length + 1)
  have hmode : In64BitMode t := in64BitMode_of_flatCode64 h.cpu.cs h.cpu.efer.lma
  have haddr : am.addr (beforeFetch s) (BitVec.add s.RIP (BitVec.ofNat 64 (3 + am.tail.length))) =
      am.addrAt s (3 + am.tail.length) := AddrMode.addr_of_gpr rfl _
  have hrip := handleRIPRelativeAddress_addrMode_run am (beforeFetch s)
    (BitVec.add s.RIP (BitVec.ofNat 64 (3 + am.tail.length)))
  rw [haddr] at hrip
  rw [mov_m64_r_form_of_write _ t u _ _ _ _ _ (hrex.operand_size s.DS) rfl rfl _ _ _ _ _ hea hrip
    hmode hwrite] at hdecode
  apply eq_of_finishDecoded (fun t : X86.State σ => some (StepResult.next (finishStep t)))
  · exact hrep
  exact step_rex_legacy0 s _ h rex 0x89 _ hrex.rexPrefix
    (legacyOpcode_of_check _ ⟨by decide, by decide⟩) hcode hlow' hdecode (hmode.of_cs_lma_eq hcs hlma)

end Step

irq_rule Kernel.Proofs.Direct.UserStepBus.mov_m64_r64_step_of_write

variable {live : JobChannel.Startup.Window.Present} {i : Fin 16}

theorem mov_m64_r64 [inst : Bindings] (s : BusCpu) (A : AddressSpace) (rex : UInt8)
    (hrex : RexWPrefix rex.toBitVec) (reg : BitVec 3) (am : AddrMode) (hv : am.Valid)
    (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) :
    letI := userFetchModel live i
    IRQ.Armed s → UserRun.SlotBacked s.external.ram i →
    (if am.isStack = true then s.SS else s.DS).is_code.isSome →
    (if am.isStack = true then s.SS else s.DS).is_64bit_mode_data_segment.isSome →
    (if am.isStack = true then s.SS else s.DS).is_stack.isSome →
    @CodeIn Uart.Bus _ (userLayout live i) (codeRange s.RIP (rex :: 0x89 :: am.modrm reg :: am.tail)) s →
    let lin := am.addrAt s (3 + am.tail.length)
    let v := (Operand.reg (gprNumber 0 (rexR rex.toBitVec) reg) : Operand 64).read s
    (∀ j < 8, IsMapped live (lin.toNat + j)) →
    (∀ j < 8, A.vaToPa (lin + BitVec.ofNat 64 j) = some (slotByte i (lin.toNat + j))) →
    ∃ t, X86.Machine.step s = some (.next t) ∧ fixedPart t = fixedPart s ∧ IRQ.Quiet t ∧
      t.RIP = BitVec.add s.RIP (BitVec.ofNat 64 (3 + am.tail.length)) ∧ t.GPR = s.GPR ∧
      t.RFLAGS = s.RFLAGS ∧ t.ZMM = s.ZMM ∧ t.MXCSR = s.MXCSR ∧
      t.external.ram = (memStore (Kernel.Spec.Machine.View.mk (a := A) s.external.ram) lin v).ram ∧
      t.external.writesRev = s.external.writesRev ∧ t.external.status = s.external.status ∧
      ∃ ops : List (Addr × UInt8), t.external.storesRev = ops ++ s.external.storesRev ∧
        ∀ x ∈ ops, (c6iMetalLayout.slotRange i).contains x.1 := by
  letI := userFetchModel live i
  letI : MemoryLayout Uart.Bus := userLayout live i
  intro ready backed sc sm ss hc lin v mapped cov
  have hlow : s.RIP.toNat + (3 + am.tail.length) ≤ memoryLimit Uart.Bus := by
    have := am.tail_length_le
    have := hc.below (by simp) (by simp; omega)
    simp only [List.length_cons] at this
    omega
  let next := BitVec.add s.RIP (BitVec.ofNat 64 (3 + am.tail.length))
  let t₁ := withNextIP (afterFetches (beforeFetch s) (3 + am.tail.length + 1)) next
  have fixed : fixedPart t₁ = fixedPart s := by
    simp only [t₁,withNextIP,fixedPart,afterFetches,beforeFetch,resetStepFields]
  have model : Ready inst live i s := ready.model
  have ht : UserState.Hardware inst i t₁ := model.hw.transfer fixed (Frame.refl _)
  have m7 := mapped 7 (by decide)
  have hi : lin.toNat + 8 ≤ 2^47 := by
    have h7 : lin.toNat + 7 < 2^32 + 2^26 := m7.2.1
    omega
  let seg := nullDataSegment (if am.isStack = true then s.SS else s.DS)
  have hs : UserAccess.SegmentOK seg lin lin := UserAccess.nullSegment _ sc sm ss lin
  have w : UserAccess.Width 64 := .inr (.inr (.inr (.inl rfl)))
  have lr : UserAccess.linearResult (UserAccess.logical t₁ seg lin 64) lin .Normal_Alignment =
      .ok (UserAccess.linearize (UserAccess.logical t₁ seg lin 64) lin) :=
    linear_normal _ _ (k := 8) rfl (endpoints_low hi (by decide))
  obtain ⟨b,hwr,ram,uart,status,ops,stores,inSlot⟩ := logicalWrite (A := A) ht model.window
    backed hs w lr mapped cov v .Memory_Type_Unknown false
  have step := IRQ.Library.Kernel.Proofs.Direct.UserStepBus.mov_m64_r64_step_of_write s ready
    rex hrex reg am hv hx hb hc.bytesAt hlow _ hwr ready.ready.repeatClear rfl rfl
  refine ⟨_,step,?_,quiet_of_fixedPart ready.ready ?_,?_,rfl,rfl,rfl,rfl,
    ram,uart,status,ops,stores,inSlot⟩
  · simp only [finishStep,t₁,withNextIP,fixedPart,afterFetches,beforeFetch,resetStepFields]
  · simp only [finishStep,t₁,withNextIP,fixedPart,afterFetches,beforeFetch,resetStepFields]
  · simp [finishStep,t₁,next,withNextIP,afterFetches,beforeFetch,resetStepFields,
      ready.ready.repeatClear,ready.ready.msr]

end Kernel.Proofs.Direct.UserStepBus
