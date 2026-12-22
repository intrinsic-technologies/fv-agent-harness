import Kernel.Proofs.WriteAlu32Prefix
import Kernel.Proofs.WriteAluDecode

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

namespace Kernel.Proofs.Direct.UserStepBus.WriteAlu
open X86 X86.Helpers X86.Machine X86Proofs

theorem encoding32 (op : WriteAlu) (rex : Option UInt8) (am : AddrMode) :
    op.bytes32 rex am = rex.toList ++ op.opcode :: am.modrm op.field :: am.tail := by
  cases op <;> rfl

variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ]

omit events in
theorem form32 (op : WriteAlu) (rex : Option UInt8) (s t u : X86.State σ) (ip : BitVec 64)
    (ctx : Instruction_Context) (mod : BitVec 2) (rm : BitVec 3)
    (hsize : ctx.operand_size = 32) (haddr : ctx.address_size = 64)
    (hr4 : ctx.rex_r4 = 0) (hr3 : ctx.rex_r3 = rexR (rex.getD 0x40).toBitVec)
    (off next addr : BitVec 64) (seg : Segment) (isRip : Bool) {baseUsesRsp : Bool}
    (hea : (Effective_Address 64 ctx mod rm 1 ip).run s =
      (.ok (off, seg, next, isRip, baseUsesRsp), t))
    (hrip : Handle_RIP_Relative_Address 64 isRip off next = .ok addr)
    (hmode : In64BitMode t) (x : BitVec 32)
    (hread : (Logical_Mem_Read seg addr 32 .Memory_Read_Modify_Write .Normal_Alignment
      false).run t = (.ok x, dataAccess t "load"))
    (hwrite : (Logical_Mem_Write (size := 32) seg addr (op.result32 rex t x).1
        .Normal_Alignment false false .Memory_Type_Unknown false).run
        (writeFlagsOutputs (dataAccess t "load") (op.result32 rex t x).2 0 next) =
      (.ok (), u)) :
    (op.execute ip ctx mod rm).run s = (.ok (), u) := by
  have hcontext :
      { ctx with operand_size := 32, address_size := 64, rex_r4 := 0, rex_r3 := rexR (rex.getD 0x40).toBitVec} = ctx := by
    cases ctx
    simp_all
  rw [← hcontext]
  cases op with
  | add reg =>
    simp only [result32, Operand.read_reg32, writeFlagsOutputs, oracleSkip_zero] at hwrite
    unfold execute X86.Instructions.ADD_MEMv_GPRv
    refine (specM_bind_run _ _ hea).trans ?_
    spec_bind_with (readGPR32_run _ _ hmode)
    refine (specM_bind_run _ _ (s := t) (value := addr) (by rw [hrip]; rfl)).trans ?_
    spec_run [Logical_Mem_Read => hread,
      X86.Instructions.Operations.ADD => add_operation _ 32 (by decide) _ _,
      Logical_Mem_Write => hwrite]
  | sub reg =>
    simp only [result32, Operand.read_reg32, writeFlagsOutputs, oracleSkip_zero] at hwrite
    unfold execute X86.Instructions.SUB_MEMv_GPRv
    refine (specM_bind_run _ _ hea).trans ?_
    spec_bind_with (readGPR32_run _ _ hmode)
    refine (specM_bind_run _ _ (s := t) (value := addr) (by rw [hrip]; rfl)).trans ?_
    spec_run [Logical_Mem_Read => hread,
      X86.Instructions.Operations.SUB => sub_operation _ 32 (by decide) _ _,
      Logical_Mem_Write => hwrite]
  | inc =>
    simp only [result32, writeFlagsOutputs, oracleSkip_zero] at hwrite
    unfold execute X86.Instructions.INC_MEMv
    refine (specM_bind_run _ _ hea).trans ?_
    refine (specM_bind_run _ _ (s := t) (value := addr) (by rw [hrip]; rfl)).trans ?_
    spec_run [Logical_Mem_Read => hread,
      X86.Instructions.Operations.INC => inc_operation _ 32 (by decide) _,
      Logical_Mem_Write => hwrite]

variable [MemoryModel σ]

theorem decode32 (s : X86.State σ) (h : ReadyToStep s) (op : WriteAlu) (pre : List UInt8)
    (ctx : Instruction_Context) (hr : ctx.rex2_prefix_present = false)
    (hl : ctx.lock_prefix_present = false) (short : pre.length ≤ 1)
    (am : AddrMode) (hcode : BytesAt s s.RIP (pre ++ op.opcode :: am.modrm op.field :: am.tail))
    (hlow : s.RIP.toNat + (pre ++ op.opcode :: am.modrm op.field :: am.tail).length ≤
      memoryLimit σ) :
    (Decode_Legacy_0 (BitVec.add s.RIP (BitVec.ofNat 64 pre.length)) ctx).run
        (afterFetches (beforeFetch s) (pre.length + 1)) =
      some ((op.execute (BitVec.add s.RIP (BitVec.ofNat 64 (pre.length + 2))) ctx am.mod am.rm).run
        (afterFetches (beforeFetch s) (pre.length + 3))) := by
  have hop := getElem?_pre_op pre op.opcode (am.modrm op.field) am.tail
  have hm := getElem?_pre_modrm pre op.opcode (am.modrm op.field) am.tail
  cases op with
  | add reg =>
    have d := decodeLegacy0_run_of_01_memory s h _ pre.length (am.modrm reg)
      (by rw [AddrMode.modrmMod_modrm]; exact am.mod_ne_three) hcode hlow
      hop hm (by omega) ctx hr hl
    rw [AddrMode.modrmMod_modrm, AddrMode.modrmReg_modrm, AddrMode.modrmRm_modrm] at d
    exact d
  | sub reg =>
    have d := decodeLegacy0_run_of_29_memory s h _ pre.length (am.modrm reg)
      (by rw [AddrMode.modrmMod_modrm]; exact am.mod_ne_three) hcode hlow
      hop hm (by omega) ctx hr hl
    rw [AddrMode.modrmMod_modrm, AddrMode.modrmReg_modrm, AddrMode.modrmRm_modrm] at d
    exact d
  | inc =>
    have d := decodeLegacy0_run_of_FF_inc_memory s h _ pre.length (am.modrm 0)
      (by rw [AddrMode.modrmMod_modrm]; exact am.mod_ne_three) (AddrMode.modrmReg_modrm _ _)
      hcode hlow hop hm (by omega) ctx hr hl
    rw [AddrMode.modrmMod_modrm, AddrMode.modrmRm_modrm] at d
    exact d

theorem stepOfAccess32 (s : X86.State σ) (h : ReadyToStep s) (op : WriteAlu) (rex : Option UInt8)
    (hrex : RexNoWPrefix (rex.getD 0x40).toBitVec) (am : AddrMode) (hv : am.Valid)
    (hx : rexX (rex.getD 0x40).toBitVec = am.rexX) (hb : rexB (rex.getD 0x40).toBitVec = am.rexB)
    (hcode : BytesAt s s.RIP (op.bytes32 rex am))
    (hlow : s.RIP.toNat + (rex.toList.length + 2 + am.tail.length) ≤ memoryLimit σ)
    (x : BitVec 32) (u : X86.State σ)
    (hread : (Logical_Mem_Read (nullDataSegment (if am.isStack = true then s.SS else s.DS))
      (am.addrAt s (rex.toList.length + 2 + am.tail.length)) 32 .Memory_Read_Modify_Write .Normal_Alignment
      false).run (afterFetches (beforeFetch s) (rex.toList.length + 2 + am.tail.length + 1)) =
      (.ok x, dataAccess (afterFetches (beforeFetch s) (rex.toList.length + 2 + am.tail.length + 1)) "load"))
    (hwrite : (Logical_Mem_Write (size := 32)
        (nullDataSegment (if am.isStack = true then s.SS else s.DS))
        (am.addrAt s (rex.toList.length + 2 + am.tail.length)) (op.result32 rex s x).1
        .Normal_Alignment false false .Memory_Type_Unknown false).run
        (writeFlagsOutputs (dataAccess (afterFetches (beforeFetch s)
          (rex.toList.length + 2 + am.tail.length + 1)) "load") (op.result32 rex s x).2 0
          (BitVec.add s.RIP (BitVec.ofNat 64 (rex.toList.length + 2 + am.tail.length)))) = (.ok (), u))
    (hrep : u.Repeat_String_Operation = false) (hcs : u.CS = s.CS)
    (hlma : u.IA32_EFER.LMA = s.IA32_EFER.LMA) :
    X86.Machine.step s translation events = some (.next (finishStep u)) := by
  rw [encoding32] at hcode
  have hlow' : s.RIP.toNat + (rex.toList ++ op.opcode :: am.modrm op.field :: am.tail).length ≤
      memoryLimit σ := by simp only [List.length_append,List.length_cons]; omega
  obtain ⟨hp,short,size,addr,hr,hl,r4,r3,ctx⟩ :=
    prefix32 s.DS (PrefixSegments.ofState s) rex hrex am hx hb
  have d := decode32 s h op rex.toList _ hr hl short am hcode hlow'
  have hea := memAlu_ea_seg_data s h rex.toList op.opcode op.field am hv [] _ ctx.toSeg
    (by simpa using hcode) (by simpa using hlow') (by have := am.tail_length_le; omega)
  rw [show rex.toList.length + 3 + am.tail.length =
      rex.toList.length + 2 + am.tail.length + 1 by omega, effSegment_of_not ctx.seg] at hea
  let t := afterFetches (beforeFetch s) (rex.toList.length + 2 + am.tail.length + 1)
  have mode : In64BitMode t := in64BitMode_of_flatCode64 h.cpu.cs h.cpu.efer.lma
  have hrip := handleRIPRelativeAddress_addrMode_run am (beforeFetch s)
    (BitVec.add s.RIP (BitVec.ofNat 64 (rex.toList.length + 2 + am.tail.length)))
  rw [AddrMode.addr_of_gpr rfl] at hrip
  have res : op.result32 rex t x = op.result32 rex s x := by cases op <;> rfl
  rw [← res] at hwrite
  rw [form32 op rex _ t u _ _ _ _ size addr r4 r3 _ _ _ _ _
    hea hrip mode x hread hwrite] at d
  have hop : LegacyOpcode op.opcode.toBitVec := by
    cases op <;> simp only [opcode] <;> exact legacyOpcode_of_check _ ⟨by decide,by decide⟩
  apply eq_of_finishDecoded (fun t : X86.State σ => some (StepResult.next (finishStep t)))
  · exact hrep
  exact step_scan_legacy0 s _ h rex.toList op.opcode _ hp hop (by omega) hcode hlow' d
    (mode.of_cs_lma_eq hcs hlma)

irq_rule Kernel.Proofs.Direct.UserStepBus.WriteAlu.stepOfAccess32

end Kernel.Proofs.Direct.UserStepBus.WriteAlu
