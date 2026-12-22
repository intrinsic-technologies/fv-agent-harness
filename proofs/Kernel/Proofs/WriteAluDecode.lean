import Kernel.Proofs.WriteAluSpec
import X86Proofs.Instructions.Sub.Generated.MR.Decode
import X86Proofs.Instructions.Add.Generated.MR.Decode
import X86Proofs.Instructions.Inc.Generated.M.Decode
import X86Proofs.Program.ReadWrite.Rmw

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

namespace Kernel.Proofs.Direct.UserStepBus.WriteAlu
open X86 X86.Helpers X86.Machine X86Proofs

def opcode : WriteAlu → UInt8
  | .sub _ => 0x29
  | .add _ => 0x01
  | .inc => 0xff

def field : WriteAlu → BitVec 3
  | .sub r | .add r => r
  | .inc => 0

theorem encoding (op : WriteAlu) (rex : UInt8) (am : AddrMode) :
    op.bytes rex am = rex :: op.opcode :: am.modrm op.field :: am.tail := by
  cases op <;> rfl

variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ]

noncomputable def execute (op : WriteAlu) (ip : BitVec 64) (ctx : Instruction_Context)
    (mod : BitVec 2) (rm : BitVec 3) : X86.Runtime.SpecM X86.Exception (X86.State σ) Unit :=
  match op with
  | .sub reg => X86.Instructions.SUB_MEMv_GPRv ip ctx mod reg rm
  | .add reg => X86.Instructions.ADD_MEMv_GPRv ip ctx mod reg rm
  | .inc => X86.Instructions.INC_MEMv ip ctx mod rm

omit events in
theorem form (op : WriteAlu) (rex : UInt8) (s t u : X86.State σ) (ip : BitVec 64)
    (ctx : Instruction_Context) (mod : BitVec 2) (rm : BitVec 3)
    (hsize : ctx.operand_size = 64) (haddr : ctx.address_size = 64)
    (hr4 : ctx.rex_r4 = 0) (hr3 : ctx.rex_r3 = rexR rex.toBitVec)
    (off next addr : BitVec 64) (seg : Segment) (isRip : Bool) {baseUsesRsp : Bool}
    (hea : (Effective_Address 64 ctx mod rm 1 ip).run s =
      (.ok (off, seg, next, isRip, baseUsesRsp), t))
    (hrip : Handle_RIP_Relative_Address 64 isRip off next = .ok addr)
    (hmode : In64BitMode t) (x : BitVec 64)
    (hread : (Logical_Mem_Read seg addr 64 .Memory_Read_Modify_Write .Normal_Alignment
      false).run t = (.ok x, dataAccess t "load"))
    (hwrite : (Logical_Mem_Write (size := 64) seg addr (op.result rex t x).1
        .Normal_Alignment false false .Memory_Type_Unknown false).run
        (writeFlagsOutputs (dataAccess t "load") (op.result rex t x).2 0 next) =
      (.ok (), u)) :
    (op.execute ip ctx mod rm).run s = (.ok (), u) := by
  have hcontext :
      { ctx with operand_size := 64, address_size := 64, rex_r4 := 0, rex_r3 := rexR rex.toBitVec} = ctx := by
    cases ctx
    simp_all
  rw [← hcontext]
  cases op with
  | add reg =>
    simp only [result, Operand.read_reg64, writeFlagsOutputs, oracleSkip_zero] at hwrite
    unfold execute X86.Instructions.ADD_MEMv_GPRv
    refine (specM_bind_run _ _ hea).trans ?_
    spec_bind_with (readGPR64_run _ _ hmode)
    refine (specM_bind_run _ _ (s := t) (value := addr) (by rw [hrip]; rfl)).trans ?_
    spec_run [Logical_Mem_Read => hread,
      X86.Instructions.Operations.ADD => add_operation _ 64 (by decide) _ _,
      Logical_Mem_Write => hwrite]
  | sub reg =>
    simp only [result, Operand.read_reg64, writeFlagsOutputs, oracleSkip_zero] at hwrite
    unfold execute X86.Instructions.SUB_MEMv_GPRv
    refine (specM_bind_run _ _ hea).trans ?_
    spec_bind_with (readGPR64_run _ _ hmode)
    refine (specM_bind_run _ _ (s := t) (value := addr) (by rw [hrip]; rfl)).trans ?_
    spec_run [Logical_Mem_Read => hread,
      X86.Instructions.Operations.SUB => sub_operation _ 64 (by decide) _ _,
      Logical_Mem_Write => hwrite]
  | inc =>
    simp only [result, writeFlagsOutputs, oracleSkip_zero] at hwrite
    unfold execute X86.Instructions.INC_MEMv
    refine (specM_bind_run _ _ hea).trans ?_
    refine (specM_bind_run _ _ (s := t) (value := addr) (by rw [hrip]; rfl)).trans ?_
    spec_run [Logical_Mem_Read => hread,
      X86.Instructions.Operations.INC => inc_operation _ 64 (by decide) _,
      Logical_Mem_Write => hwrite]

variable [MemoryModel σ]

theorem decode (s : X86.State σ) (h : ReadyToStep s) (op : WriteAlu) (rex : UInt8)
    (am : AddrMode) (hcode : BytesAt s s.RIP (rex :: op.opcode :: am.modrm op.field :: am.tail))
    (hlow : s.RIP.toNat + (rex :: op.opcode :: am.modrm op.field :: am.tail).length ≤
      memoryLimit σ) :
    (Decode_Legacy_0 (BitVec.add s.RIP 1#64) (rexContext s.DS rex.toBitVec)).run
        (afterFetches (beforeFetch s) 2) =
      some ((op.execute (BitVec.add s.RIP 3#64) (rexContext s.DS rex.toBitVec) am.mod am.rm).run
        (afterFetches (beforeFetch s) 4)) := by
  cases op with
  | add reg =>
    have d := decodeLegacy0_run_of_01_memory s h _ 1 (am.modrm reg)
      (by rw [AddrMode.modrmMod_modrm]; exact am.mod_ne_three) hcode hlow
      rfl rfl (by decide) (rexContext s.DS rex.toBitVec) rfl rfl
    rw [AddrMode.modrmMod_modrm, AddrMode.modrmReg_modrm, AddrMode.modrmRm_modrm] at d
    exact d
  | sub reg =>
    have d := decodeLegacy0_run_of_29_memory s h _ 1 (am.modrm reg)
      (by rw [AddrMode.modrmMod_modrm]; exact am.mod_ne_three) hcode hlow
      rfl rfl (by decide) (rexContext s.DS rex.toBitVec) rfl rfl
    rw [AddrMode.modrmMod_modrm, AddrMode.modrmReg_modrm, AddrMode.modrmRm_modrm] at d
    exact d
  | inc =>
    have d := decodeLegacy0_run_of_FF_inc_memory s h _ 1 (am.modrm 0)
      (by rw [AddrMode.modrmMod_modrm]; exact am.mod_ne_three) (AddrMode.modrmReg_modrm _ _)
      hcode hlow rfl rfl (by decide) (rexContext s.DS rex.toBitVec) rfl rfl
    rw [AddrMode.modrmMod_modrm, AddrMode.modrmRm_modrm] at d
    exact d

theorem stepOfAccess (s : X86.State σ) (h : ReadyToStep s) (op : WriteAlu) (rex : UInt8)
    (hrex : RexWPrefix rex.toBitVec) (am : AddrMode) (hv : am.Valid)
    (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB)
    (hcode : BytesAt s s.RIP (op.bytes rex am))
    (hlow : s.RIP.toNat + (3 + am.tail.length) ≤ memoryLimit σ)
    (x : BitVec 64) (u : X86.State σ)
    (hread : (Logical_Mem_Read (nullDataSegment (if am.isStack = true then s.SS else s.DS))
      (am.addrAt s (3 + am.tail.length)) 64 .Memory_Read_Modify_Write .Normal_Alignment
      false).run (afterFetches (beforeFetch s) (3 + am.tail.length + 1)) =
      (.ok x, dataAccess (afterFetches (beforeFetch s) (3 + am.tail.length + 1)) "load"))
    (hwrite : (Logical_Mem_Write (size := 64)
        (nullDataSegment (if am.isStack = true then s.SS else s.DS))
        (am.addrAt s (3 + am.tail.length)) (op.result rex s x).1
        .Normal_Alignment false false .Memory_Type_Unknown false).run
        (writeFlagsOutputs (dataAccess (afterFetches (beforeFetch s)
          (3 + am.tail.length + 1)) "load") (op.result rex s x).2 0
          (BitVec.add s.RIP (BitVec.ofNat 64 (3 + am.tail.length)))) = (.ok (), u))
    (hrep : u.Repeat_String_Operation = false) (hcs : u.CS = s.CS)
    (hlma : u.IA32_EFER.LMA = s.IA32_EFER.LMA) :
    X86.Machine.step s translation events = some (.next (finishStep u)) := by
  rw [encoding] at hcode
  have hlow' : s.RIP.toNat + (rex :: op.opcode :: am.modrm op.field :: am.tail).length ≤
      memoryLimit σ := by simp only [List.length_cons]; omega
  have d := decode s h op rex am hcode hlow'
  have hc : BytesAt (beforeFetch s) (beforeFetch s).RIP
      (rex :: op.opcode :: am.modrm op.field :: am.tail) := hcode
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
  have mode : In64BitMode t := in64BitMode_of_flatCode64 h.cpu.cs h.cpu.efer.lma
  have ha : am.addr (beforeFetch s) (BitVec.add s.RIP (BitVec.ofNat 64 (3 + am.tail.length))) =
      am.addrAt s (3 + am.tail.length) := AddrMode.addr_of_gpr rfl _
  have hrip := handleRIPRelativeAddress_addrMode_run am (beforeFetch s)
    (BitVec.add s.RIP (BitVec.ofNat 64 (3 + am.tail.length)))
  rw [ha] at hrip
  have res : op.result rex t x = op.result rex s x := by cases op <;> rfl
  rw [← res] at hwrite
  rw [form op rex _ t u _ _ _ _ (hrex.operand_size s.DS) rfl rfl rfl _ _ _ _ _
    hea hrip mode x hread hwrite] at d
  have hop : LegacyOpcode op.opcode.toBitVec := by
    cases op <;> simp only [opcode] <;> exact legacyOpcode_of_check _ ⟨by decide,by decide⟩
  apply eq_of_finishDecoded (fun t : X86.State σ => some (StepResult.next (finishStep t)))
  · exact hrep
  exact step_rex_legacy0 s _ h rex op.opcode _ hrex.rexPrefix hop hcode hlow' d
    (mode.of_cs_lma_eq hcs hlma)

irq_rule Kernel.Proofs.Direct.UserStepBus.WriteAlu.stepOfAccess

end Kernel.Proofs.Direct.UserStepBus.WriteAlu
