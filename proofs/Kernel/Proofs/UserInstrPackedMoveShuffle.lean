import Kernel.Proofs.UserInstrPackedMoveBase
import X86Proofs.Instructions.Pshuflw.Operation
import X86Proofs.Instructions.Pshufhw.Operation
import X86Proofs.Step.Decode.Legacy1Opcode70

namespace Kernel.Proofs.Direct.UserInstr.FxMove
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
set_option pp.structureInstances false
set_option backward.isDefEq.lazyWhnfCore false

variable [inst : Bindings] {i : Fin 16} {s z : BusCpu} {ip : Addr} {c : Instruction_Context}
  {n j k : Nat} {x b : BitVec 8} {keep : Bool}

def shufwMem (ip : Addr) (context : Instruction_Context) (m : BitVec 2) (reg rm : BitVec 3) :
    Fx.Action Unit := do
  let address_size : Int := context.address_size
  let register_size : Int := 64
  let disp8n : Int := 1
  let (ea_offset, segment, next_ip0, is_rip_relative, _base_uses_rsp) ←
    Effective_Address address_size context m rm disp8n ip
  let imm8 : Runtime.Bits 8 ← Mem_Fetch next_ip0 8
  let effective_address : Runtime.Bits 64 ← Handle_RIP_Relative_Address address_size
    is_rip_relative ea_offset (← Std.Bits.Add_int (n := 64) next_ip0 1)
  if context.lock_prefix_present then
    liftM (Report_Invalid_Opcode)
  if context.osz_prefix_present then
    liftM (Report_Invalid_Opcode)
  if (context.rep_prefix != 0) then
    liftM (Report_Invalid_Opcode)
  if ((← CR0.EM) == 0b1) then
    liftM (Report_Invalid_Opcode)
  if ((← CR0.TS) == 0b1) then
    liftM (Report_Not_Available_Exception)
  FP87.Check_For_Pending_Unmasked_Floating_Point_Exceptions
  let src1 : Runtime.Bits register_size ← Logical_Mem_Read segment effective_address
    register_size Memory_Access_Type.Memory_Read Memory_Alignment_Type.Normal_Alignment false
  FP87_Status.setTOP 0b000
  Next_IP.assign (← Std.Bits.Add_int (n := 64) next_ip0 1)
  let result : Runtime.Bits register_size ← pure (pshufwSpec src1 imm8)
  Write_MMX reg result
  FP87_Tag_Word.assign (← Std.Bits.Zero 16)

def shufwReg (ip : Addr) (context : Instruction_Context) (reg rm : BitVec 3) :
    Fx.Action Unit := do
  let register_size : Int := 64
  let src1 : Runtime.Bits register_size := Runtime.BitSlice.get (← Read_MMX rm) 0 register_size
  let imm8 : Runtime.Bits 8 ← Mem_Fetch ip 8
  if context.lock_prefix_present then
    liftM (Report_Invalid_Opcode)
  if context.osz_prefix_present then
    liftM (Report_Invalid_Opcode)
  if (context.rep_prefix != 0) then
    liftM (Report_Invalid_Opcode)
  if ((← CR0.EM) == 0b1) then
    liftM (Report_Invalid_Opcode)
  if ((← CR0.TS) == 0b1) then
    liftM (Report_Not_Available_Exception)
  FP87.Check_For_Pending_Unmasked_Floating_Point_Exceptions
  FP87_Status.setTOP 0b000
  Next_IP.assign (← Std.Bits.Add_int (n := 64) ip 1)
  let result : Runtime.Bits register_size ← pure (pshufwSpec src1 imm8)
  Write_MMX reg result
  FP87_Tag_Word.assign (← Std.Bits.Zero 16)

open scoped X86.Runtime.Syntax in
def shufdMem (ip : Addr) (context : Instruction_Context) (m : BitVec 2) (reg rm : BitVec 3) :
    Fx.Action Unit := do
  let address_size : Int := context.address_size
  let register_size : Int := 128
  let disp8n : Int := 1
  let (ea_offset, segment, next_ip0, is_rip_relative, _base_uses_rsp) ←
    Effective_Address address_size context m rm disp8n ip
  let imm8 : Runtime.Bits 8 ← Mem_Fetch next_ip0 8
  let effective_address : Runtime.Bits 64 ← Handle_RIP_Relative_Address address_size
    is_rip_relative ea_offset (← Std.Bits.Add_int (n := 64) next_ip0 1)
  if context.lock_prefix_present then
    liftM (Report_Invalid_Opcode)
  if (context.rep_prefix != 0) then
    liftM (Report_Invalid_Opcode)
  if ((← CR4.OSFXSR) == 0b0) then
    liftM (Report_Invalid_Opcode)
  if ((← CR0.EM) == 0b1) then
    liftM (Report_Invalid_Opcode)
  if ((← CR0.TS) == 0b1) then
    liftM (Report_Not_Available_Exception)
  let src1 : Runtime.Bits register_size ← Logical_Mem_Read segment effective_address
    register_size Memory_Access_Type.Memory_Read Memory_Alignment_Type.Explicitly_Aligned false
  Next_IP.assign (← Std.Bits.Add_int (n := 64) next_ip0 1)
  let result : Runtime.Bits register_size ← pure (pshufdSpec src1 imm8)
  Write_XMM (size := register_size) (Runtime.concatBits (leftSize := 2) (rightSize := 3)
    (Runtime.concatBits (leftSize := 1) (rightSize := 1) context.rex_r4 context.rex_r3) reg)
    result (context.vex_prefix_present or context.evex_prefix_present)

open scoped X86.Runtime.Syntax in
def shufdReg (ip : Addr) (context : Instruction_Context) (m : BitVec 2) (reg rm : BitVec 3) :
    Fx.Action Unit := do
  let register_size : Int := 128
  let src1 : Runtime.Bits register_size ← Read_XMM (← Calculate_RM m rm context) register_size
  let imm8 : Runtime.Bits 8 ← Mem_Fetch ip 8
  if context.lock_prefix_present then
    liftM (Report_Invalid_Opcode)
  if (context.rep_prefix != 0) then
    liftM (Report_Invalid_Opcode)
  if ((← CR4.OSFXSR) == 0b0) then
    liftM (Report_Invalid_Opcode)
  if ((← CR0.EM) == 0b1) then
    liftM (Report_Invalid_Opcode)
  if ((← CR0.TS) == 0b1) then
    liftM (Report_Not_Available_Exception)
  Next_IP.assign (← Std.Bits.Add_int (n := 64) ip 1)
  let result : Runtime.Bits register_size ← pure (pshufdSpec src1 imm8)
  Write_XMM (size := register_size) (Runtime.concatBits (leftSize := 2) (rightSize := 3)
    (Runtime.concatBits (leftSize := 1) (rightSize := 1) context.rex_r4 context.rex_r3) reg)
    result (context.vex_prefix_present or context.evex_prefix_present)

theorem shufwMem_total (ip : Addr) (c : Instruction_Context) (m : BitVec 2) (r rm : BitVec 3) :
    Total (Instructions.PSHUFW_MMXq_MEMq_IMMb ip c m r rm) (shufwMem ip c m r rm) := by
  unfold Instructions.PSHUFW_MMXq_MEMq_IMMb shufwMem
  repeat' total_step

theorem shufwReg_total (ip : Addr) (c : Instruction_Context) (r rm : BitVec 3) :
    Total (Instructions.PSHUFW_MMXq_MMXq_IMMb ip c r rm) (shufwReg ip c r rm) := by
  unfold Instructions.PSHUFW_MMXq_MMXq_IMMb shufwReg
  repeat' total_step

theorem shufdMem_total (ip : Addr) (c : Instruction_Context) (m : BitVec 2) (r rm : BitVec 3) :
    Total (Instructions.PSHUFD_XMMdq_MEMdq_IMMb ip c m r rm) (shufdMem ip c m r rm) := by
  unfold Instructions.PSHUFD_XMMdq_MEMdq_IMMb shufdMem
  repeat' total_step

theorem shufdReg_total (ip : Addr) (c : Instruction_Context) (m : BitVec 2) (r rm : BitVec 3) :
    Total (Instructions.PSHUFD_XMMdq_XMMdq_IMMb ip c m r rm) (shufdReg ip c m r rm) := by
  unfold Instructions.PSHUFD_XMMdq_XMMdq_IMMb shufdReg
  repeat' total_step

set_option hygiene false in
local macro "shuf_mmx_tail" : tactic => `(tactic| (
  apply Fx.Sets.setTOP
  apply setsAdd
  refine (Fx.Sets.next _).thenUniform fun _ => ?_
  refine Fx.Uniform.bind (Fx.Uniform.pure _) fun _ => ?_
  refine Fx.Uniform.bind (Fx.Uniform.writeMMX _ _) fun _ => ?_
  exact Fx.Uniform.tagZero))

theorem form70_1 (op : Opcode i s true c ip x n j keep)
    (d : DecoderState inst i s) (extra : OperandState s) (m : BitVec 2) (r rm : BitVec 3)
    (md : m ≠ 3) : Selected op k (shufwMem (BitVec.add ip 2#64) c m r rm) := by
  unfold shufwMem
  refine Selected.addressImm d md (fun _ _ next _ _ _ canon which => ?_)
  refine Selected.imm d next (fun _ _ => ?_)
  apply Selected.addAt
  refine Selected.relative d extra which (fun _ _ hs => ?_)
  repeat apply Selected.branch d
  apply Selected.cr0 d
  apply Selected.checkPending d
  intro decode
  refine Fx.Selected.read (op := op) (N := 64) decode d hs (by unfold UserAccess.Width; decide)
    canon fun _ => ?_
  shuf_mmx_tail

theorem form70_2 (op : Opcode i s true c ip x n j keep)
    (d : DecoderState inst i s) (r rm : BitVec 3) :
    Selected op k (shufwReg (BitVec.add ip 2#64) c r rm) := by
  unfold shufwReg
  refine Selected.mmx _ (fun _ => ?_)
  refine Selected.imm d _ (fun _ _ => ?_)
  repeat apply Selected.branch d
  apply Selected.cr0 d
  apply Selected.checkPending d
  refine regAt op d (canon3 op d) ?_
  shuf_mmx_tail

theorem form70_3 (op : Opcode i s true c ip x n j keep)
    (d : DecoderState inst i s) (extra : OperandState s) (m : BitVec 2) (r rm : BitVec 3)
    (md : m ≠ 3) : Selected op k (shufdMem (BitVec.add ip 2#64) c m r rm) := by
  unfold shufdMem
  refine Selected.addressImm d md (fun _ _ next _ _ _ canon which => ?_)
  refine Selected.imm d next (fun _ _ => ?_)
  apply Selected.addAt
  refine Selected.relative d extra which (fun _ _ hs => ?_)
  repeat apply Selected.branch d
  apply Selected.cr4 d
  apply Selected.cr0 d
  refine Selected.read d hs (size := 128) (by unfold UserAccess.Width; decide) _ (fun _ => ?_)
  apply Loaded.sets d canon
  apply setsAdd
  refine (Fx.Sets.next _).thenUniform (fun _ => ?_)
  refine (Fx.Uniform.pure _).bind (fun val => ?_)
  exact write op _ val

theorem form70_4 (op : Opcode i s true c ip x n j keep)
    (d : DecoderState inst i s) (m : BitVec 2) (r rm : BitVec 3) (md : m = 3) :
    Selected op k (shufdReg (BitVec.add ip 2#64) c m r rm) := by
  unfold shufdReg
  apply Selected.rm md
  refine Selected.xmm d _ 128 (by decide) (by decide) (fun _ => ?_)
  refine Selected.imm d _ (fun _ _ => ?_)
  repeat apply Selected.branch d
  apply Selected.cr4 d
  apply Selected.cr0 d
  refine regAt op d (canon3 op d) ?_
  apply setsAdd
  refine (Fx.Sets.next _).thenUniform (fun _ => ?_)
  refine (Fx.Uniform.pure _).bind (fun val => ?_)
  exact write op _ val

theorem form70_5 (op : Opcode i s true c ip x n j keep)
    (d : DecoderState inst i s) (extra : OperandState s) (m : BitVec 2) (r rm : BitVec 3)
    (md : m ≠ 3) :
    Selected op k (Instructions.PSHUFLW_XMMdq_MEMdq_IMMb (BitVec.add ip 2#64) c m r rm) := by
  unfold Instructions.PSHUFLW_XMMdq_MEMdq_IMMb
  refine Selected.addressImm d md (fun _ _ next _ _ _ canon which => ?_)
  refine Selected.imm d next (fun _ _ => ?_)
  apply Selected.addAt
  refine Selected.relative d extra which (fun _ _ hs => ?_)
  repeat apply Selected.branch d
  apply Selected.cr4 d
  apply Selected.cr0 d
  refine Selected.read d hs (size := 128) (by unfold UserAccess.Width; decide) _ (fun src => ?_)
  apply Loaded.sets d canon
  apply setsAdd
  refine (Fx.Sets.next _).thenUniform (fun _ => ?_)
  refine (Fx.Uniform.lift (pshuflw_operation src _)).bind (fun val => ?_)
  exact write op _ val

theorem form70_6 (op : Opcode i s true c ip x n j keep)
    (d : DecoderState inst i s) (m : BitVec 2) (r rm : BitVec 3) (md : m = 3) :
    Selected op k (Instructions.PSHUFLW_XMMdq_XMMdq_IMMb (BitVec.add ip 2#64) c m r rm) := by
  unfold Instructions.PSHUFLW_XMMdq_XMMdq_IMMb
  apply Selected.rm md
  refine Selected.xmm d _ 128 (by decide) (by decide) (fun src => ?_)
  refine Selected.imm d _ (fun _ _ => ?_)
  repeat apply Selected.branch d
  apply Selected.cr4 d
  apply Selected.cr0 d
  refine regAt op d (canon3 op d) ?_
  apply setsAdd
  refine (Fx.Sets.next _).thenUniform (fun _ => ?_)
  refine (Fx.Uniform.lift (pshuflw_operation src _)).bind (fun val => ?_)
  exact write op _ val

theorem form70_7 (op : Opcode i s true c ip x n j keep)
    (d : DecoderState inst i s) (extra : OperandState s) (m : BitVec 2) (r rm : BitVec 3)
    (md : m ≠ 3) :
    Selected op k (Instructions.PSHUFHW_XMMdq_MEMdq_IMMb (BitVec.add ip 2#64) c m r rm) := by
  unfold Instructions.PSHUFHW_XMMdq_MEMdq_IMMb
  refine Selected.addressImm d md (fun _ _ next _ _ _ canon which => ?_)
  refine Selected.imm d next (fun _ _ => ?_)
  apply Selected.addAt
  refine Selected.relative d extra which (fun _ _ hs => ?_)
  repeat apply Selected.branch d
  apply Selected.cr4 d
  apply Selected.cr0 d
  refine Selected.read d hs (size := 128) (by unfold UserAccess.Width; decide) _ (fun src => ?_)
  apply Loaded.sets d canon
  apply setsAdd
  refine (Fx.Sets.next _).thenUniform (fun _ => ?_)
  refine (Fx.Uniform.lift (pshufhw_operation src _)).bind (fun val => ?_)
  exact write op _ val

theorem form70_8 (op : Opcode i s true c ip x n j keep)
    (d : DecoderState inst i s) (m : BitVec 2) (r rm : BitVec 3) (md : m = 3) :
    Selected op k (Instructions.PSHUFHW_XMMdq_XMMdq_IMMb (BitVec.add ip 2#64) c m r rm) := by
  unfold Instructions.PSHUFHW_XMMdq_XMMdq_IMMb
  apply Selected.rm md
  refine Selected.xmm d _ 128 (by decide) (by decide) (fun src => ?_)
  refine Selected.imm d _ (fun _ _ => ?_)
  repeat apply Selected.branch d
  apply Selected.cr4 d
  apply Selected.cr0 d
  refine regAt op d (canon3 op d) ?_
  apply setsAdd
  refine (Fx.Sets.next _).thenUniform (fun _ => ?_)
  refine (Fx.Uniform.lift (pshufhw_operation src _)).bind (fun val => ?_)
  exact write op _ val

private def Forms70 (b : BitVec 8) (sel : Except (Runtime.Error Empty) Int) : Prop :=
  (sel = .ok 1 ∧ b.extractLsb' 6 2 ≠ 3#2) ∨
  (sel = .ok 2 ∧ b.extractLsb' 6 2 = 3#2) ∨
  (sel = .ok 3 ∧ b.extractLsb' 6 2 ≠ 3#2) ∨
  (sel = .ok 4 ∧ b.extractLsb' 6 2 = 3#2) ∨
  (sel = .ok 5 ∧ b.extractLsb' 6 2 ≠ 3#2) ∨
  (sel = .ok 6 ∧ b.extractLsb' 6 2 = 3#2) ∨
  (sel = .ok 7 ∧ b.extractLsb' 6 2 ≠ 3#2) ∨
  (sel = .ok 8 ∧ b.extractLsb' 6 2 = 3#2) ∨
  sel = .ok (-1) ∨
  sel = .ok (-2) ∨
  sel = .ok 0

omit inst in
private theorem select70 (c : Instruction_Context) (b : BitVec 8) (mm : Bool) :
    Forms70 b (Select_Legacy_1_Opcode_70 c true mm true b) := by
  by_cases md : b.extractLsb' 6 2 = 3#2 <;>
    simp [Select_Legacy_1_Opcode_70,x86_runtime,pure,Except.pure,md,HAnd.hAnd,AndOp.and,strictAnd]
  all_goals repeat' split
  all_goals simp [Forms70,md]

theorem move70 (op : Opcode i s true c ip 0x70 n j keep)
    (d : DecoderState inst i s) (extra : OperandState s) : PathReplay i s := by
  obtain ⟨r,k,fault,read⟩ := d.bytes.fetch (n := j) (BitVec.add ip 1#64)
  refine PSelected.dispatch (op := op) (fun z v =>
    decodeLegacy1_run_of_opcode70 _ _ _ _ op.legacy.1.1.2.1 (d.mode.after v j) (op.read z v)) ?_
  unfold Decode_Legacy_1_Opcode_70
  apply PSelected.add 1
  cases r with
  | error e =>
    intro decode
    exact op.fetchError d k (fault e rfl) fun z v =>
      (decode z v).trans (partialSpecM_bind_run_error _ _ (congrArg some (read z v)))
  | ok b =>
    refine PSelected.step b read ?_
    refine PSelected.step true (fun z v => d.mode.after v k) ?_
    obtain ⟨mm,hmm⟩ := Fx.mmx d k
    refine PSelected.step mm (fun z v => readCPUIDFeature_run (hmm z v)) ?_
    refine PSelected.step true (fun z _ => by
      unfold CPUID_SSE2
      exact readCPUIDFeature_run (Fx.sse2 d.hardware.machine.env _)) ?_
    have choice := select70 c b mm
    unfold Forms70 at choice
    rcases choice with ⟨sel,md⟩|⟨sel,md⟩|⟨sel,md⟩|⟨sel,md⟩|⟨sel,md⟩|⟨sel,md⟩|⟨sel,md⟩|⟨sel,md⟩|
      sel|sel|sel
    · apply PSelected.lift sel
      apply PSelected.add 2
      exact PSelected.unitPartial (shufwMem_total _ _ _ _ _) (form70_1 op d extra _ _ _ md)
    · apply PSelected.lift sel
      apply PSelected.add 2
      exact PSelected.unitPartial (shufwReg_total _ _ _ _) (form70_2 op d _ _)
    · apply PSelected.lift sel
      apply PSelected.add 2
      exact PSelected.unitPartial (shufdMem_total _ _ _ _ _) (form70_3 op d extra _ _ _ md)
    · apply PSelected.lift sel
      apply PSelected.add 2
      exact PSelected.unitPartial (shufdReg_total _ _ _ _ _) (form70_4 op d _ _ _ md)
    · apply PSelected.lift sel
      apply PSelected.add 2
      exact PSelected.unitTotal (form70_5 op d extra _ _ _ md)
    · apply PSelected.lift sel
      apply PSelected.add 2
      exact PSelected.unitTotal (form70_6 op d _ _ _ md)
    · apply PSelected.lift sel
      apply PSelected.add 2
      exact PSelected.unitTotal (form70_7 op d extra _ _ _ md)
    · apply PSelected.lift sel
      apply PSelected.add 2
      exact PSelected.unitTotal (form70_8 op d _ _ _ md)
    · apply PSelected.lift sel
      exact PSelected.unitTotal (gap op "disabled decoder capability: CPUID_MMX" (by decide +kernel))
    · apply PSelected.lift sel
      exact PSelected.unitTotal (gap op "disabled decoder capability: CPUID_MMX" (by decide +kernel))
    · apply PSelected.lift sel
      exact PSelected.last (gap op "unselected instruction form" (by decide +kernel))

end Kernel.Proofs.Direct.UserInstr.FxMove
