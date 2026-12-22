import Kernel.Proofs.UserInstrSystemGroupVerifyForm

namespace Kernel.Proofs.Direct.UserInstr
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Statement
open scoped X86.Machine.Hardware X86.Runtime.Syntax
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

namespace SixDecode
variable [inst : Bindings]

omit inst in
theorem selReg0 (c : Instruction_Context) (b : BitVec 8) (hm : b.extractLsb' 6 2 = 3#2)
    (hr : b.extractLsb' 3 3 = 0#3) : Select_Legacy_1_Opcode_00 c true b = .ok 7 := by
  simp [Select_Legacy_1_Opcode_00,x86_runtime,pure,Except.pure,hm,hr,HAnd.hAnd,AndOp.and,strictAnd]

omit inst in
theorem selMem0 (c : Instruction_Context) (b : BitVec 8) (hm : b.extractLsb' 6 2 ≠ 3#2)
    (hr : b.extractLsb' 3 3 = 0#3) : Select_Legacy_1_Opcode_00 c true b = .ok 8 := by
  simp [Select_Legacy_1_Opcode_00,x86_runtime,pure,Except.pure,hm,hr,HAnd.hAnd,AndOp.and,strictAnd]

omit inst in
theorem selReg1 (c : Instruction_Context) (b : BitVec 8) (hm : b.extractLsb' 6 2 = 3#2)
    (hr : b.extractLsb' 3 3 = 1#3) : Select_Legacy_1_Opcode_00 c true b = .ok 9 := by
  simp [Select_Legacy_1_Opcode_00,x86_runtime,pure,Except.pure,hm,hr,HAnd.hAnd,AndOp.and,strictAnd]

omit inst in
theorem selMem1 (c : Instruction_Context) (b : BitVec 8) (hm : b.extractLsb' 6 2 ≠ 3#2)
    (hr : b.extractLsb' 3 3 = 1#3) : Select_Legacy_1_Opcode_00 c true b = .ok 10 := by
  simp [Select_Legacy_1_Opcode_00,x86_runtime,pure,Except.pure,hm,hr,HAnd.hAnd,AndOp.and,strictAnd]

omit inst in
theorem selReg2 (c : Instruction_Context) (b : BitVec 8) (hm : b.extractLsb' 6 2 = 3#2)
    (hr : b.extractLsb' 3 3 = 2#3) : Select_Legacy_1_Opcode_00 c true b = .ok 5 := by
  simp [Select_Legacy_1_Opcode_00,x86_runtime,pure,Except.pure,hm,hr,HAnd.hAnd,AndOp.and,strictAnd]

omit inst in
theorem selMem2 (c : Instruction_Context) (b : BitVec 8) (hm : b.extractLsb' 6 2 ≠ 3#2)
    (hr : b.extractLsb' 3 3 = 2#3) : Select_Legacy_1_Opcode_00 c true b = .ok 6 := by
  simp [Select_Legacy_1_Opcode_00,x86_runtime,pure,Except.pure,hm,hr,HAnd.hAnd,AndOp.and,strictAnd]

omit inst in
theorem selReg3 (c : Instruction_Context) (b : BitVec 8) (hm : b.extractLsb' 6 2 = 3#2)
    (hr : b.extractLsb' 3 3 = 3#3) : Select_Legacy_1_Opcode_00 c true b = .ok 11 := by
  simp [Select_Legacy_1_Opcode_00,x86_runtime,pure,Except.pure,hm,hr,HAnd.hAnd,AndOp.and,strictAnd]

omit inst in
theorem selMem3 (c : Instruction_Context) (b : BitVec 8) (hm : b.extractLsb' 6 2 ≠ 3#2)
    (hr : b.extractLsb' 3 3 = 3#3) : Select_Legacy_1_Opcode_00 c true b = .ok 12 := by
  simp [Select_Legacy_1_Opcode_00,x86_runtime,pure,Except.pure,hm,hr,HAnd.hAnd,AndOp.and,strictAnd]

omit inst in
theorem selReg4 (c : Instruction_Context) (b : BitVec 8) (hm : b.extractLsb' 6 2 = 3#2)
    (hr : b.extractLsb' 3 3 = 4#3) : Select_Legacy_1_Opcode_00 c true b = .ok 1 := by
  simp [Select_Legacy_1_Opcode_00,x86_runtime,pure,Except.pure,hm,hr,HAnd.hAnd,AndOp.and,strictAnd]

omit inst in
theorem selMem4 (c : Instruction_Context) (b : BitVec 8) (hm : b.extractLsb' 6 2 ≠ 3#2)
    (hr : b.extractLsb' 3 3 = 4#3) : Select_Legacy_1_Opcode_00 c true b = .ok 2 := by
  simp [Select_Legacy_1_Opcode_00,x86_runtime,pure,Except.pure,hm,hr,HAnd.hAnd,AndOp.and,strictAnd]

omit inst in
theorem selReg5 (c : Instruction_Context) (b : BitVec 8) (hm : b.extractLsb' 6 2 = 3#2)
    (hr : b.extractLsb' 3 3 = 5#3) : Select_Legacy_1_Opcode_00 c true b = .ok 3 := by
  simp [Select_Legacy_1_Opcode_00,x86_runtime,pure,Except.pure,hm,hr,HAnd.hAnd,AndOp.and,strictAnd]

omit inst in
theorem selMem5 (c : Instruction_Context) (b : BitVec 8) (hm : b.extractLsb' 6 2 ≠ 3#2)
    (hr : b.extractLsb' 3 3 = 5#3) : Select_Legacy_1_Opcode_00 c true b = .ok 4 := by
  simp [Select_Legacy_1_Opcode_00,x86_runtime,pure,Except.pure,hm,hr,HAnd.hAnd,AndOp.and,strictAnd]

omit inst in
theorem selNone6 (c : Instruction_Context) (b : BitVec 8) (hr : b.extractLsb' 3 3 = 6#3) :
    Select_Legacy_1_Opcode_00 c true b = .ok 0 := by
  simp [Select_Legacy_1_Opcode_00,x86_runtime,pure,Except.pure,hr,HAnd.hAnd,AndOp.and,strictAnd]

omit inst in
theorem selNone7 (c : Instruction_Context) (b : BitVec 8) (hr : b.extractLsb' 3 3 = 7#3) :
    Select_Legacy_1_Opcode_00 c true b = .ok 0 := by
  simp [Select_Legacy_1_Opcode_00,x86_runtime,pure,Except.pure,hr,HAnd.hAnd,AndOp.and,strictAnd]

def reserved6 (ip : Addr) (c : Instruction_Context) (b : BitVec 8) : Prefix.SM Unit :=
  if (c.rep_prefix == 0 or c.rep_prefix == 243) then liftM Report_Invalid_Opcode
  else do
    Fault_Legacy_1_Opcode_00_CPUID ip c b
    Unimplemented_Feature "unselected instruction form" false true

theorem reserved6Stops {i : Fin 16} {s : BusCpu} {k : Nat} (env : Walk.PlatformControls inst)
    (mode : Prefix.Mode s) (mem : Prefix.Bytes i s) (ip : Addr) (c : Instruction_Context)
    (b : BitVec 8) :
    Prefix.Stops i s k "unimplemented feature: unselected instruction form" (do
      Fault_Legacy_1_Opcode_00_CPUID ip c b
      Unimplemented_Feature "unselected instruction form" false true : Prefix.SM Unit) := by
  unfold Fault_Legacy_1_Opcode_00_CPUID
  stops_ud "unimplemented feature: unselected instruction form"

def body (ip : Addr) (c : Instruction_Context) (b : BitVec 8) : Prefix.SM Unit :=
  if b.extractLsb' 3 3 = 0#3 then
    (if b.extractLsb' 6 2 = 3#2 then Instructions.SLDT_GPRv (BitVec.add ip 2#64) c (b.extractLsb' 0 3)
     else Instructions.SLDT_MEMw (BitVec.add ip 2#64) c (b.extractLsb' 6 2) (b.extractLsb' 0 3))
  else if b.extractLsb' 3 3 = 1#3 then
    (if b.extractLsb' 6 2 = 3#2 then Instructions.STR_GPRv (BitVec.add ip 2#64) c (b.extractLsb' 0 3)
     else Instructions.STR_MEMw (BitVec.add ip 2#64) c (b.extractLsb' 6 2) (b.extractLsb' 0 3))
  else if b.extractLsb' 3 3 = 2#3 then
    (if b.extractLsb' 6 2 = 3#2 then Instructions.LLDT_GPR16 (BitVec.add ip 2#64) c (b.extractLsb' 0 3)
     else Instructions.LLDT_MEMw (BitVec.add ip 2#64) c (b.extractLsb' 6 2) (b.extractLsb' 0 3))
  else if b.extractLsb' 3 3 = 3#3 then
    (if b.extractLsb' 6 2 = 3#2 then Instructions.LTR_GPR16 (BitVec.add ip 2#64) c (b.extractLsb' 0 3)
     else Instructions.LTR_MEMw (BitVec.add ip 2#64) c (b.extractLsb' 6 2) (b.extractLsb' 0 3))
  else if b.extractLsb' 3 3 = 4#3 then
    (if b.extractLsb' 6 2 = 3#2 then Instructions.VERR_GPR16 (BitVec.add ip 2#64) c (b.extractLsb' 0 3)
     else Instructions.VERR_MEMw (BitVec.add ip 2#64) c (b.extractLsb' 6 2) (b.extractLsb' 0 3))
  else if b.extractLsb' 3 3 = 5#3 then
    (if b.extractLsb' 6 2 = 3#2 then Instructions.VERW_GPR16 (BitVec.add ip 2#64) c (b.extractLsb' 0 3)
     else Instructions.VERW_MEMw (BitVec.add ip 2#64) c (b.extractLsb' 6 2) (b.extractLsb' 0 3))
  else if b.extractLsb' 3 3 = 6#3 then reserved6 ip c b
  else liftM Report_Invalid_Opcode

omit inst in
theorem reg7 (b : BitVec 8) (h0 : ¬ b.extractLsb' 3 3 = 0#3) (h1 : ¬ b.extractLsb' 3 3 = 1#3)
    (h2 : ¬ b.extractLsb' 3 3 = 2#3) (h3 : ¬ b.extractLsb' 3 3 = 3#3) (h4 : ¬ b.extractLsb' 3 3 = 4#3)
    (h5 : ¬ b.extractLsb' 3 3 = 5#3) (h6 : ¬ b.extractLsb' 3 3 = 6#3) : b.extractLsb' 3 3 = 7#3 := by
  bv_omega

theorem selected (ip : Addr) (c : Instruction_Context) (s t : BusCpu) (b : BitVec 8)
    (read : (Mem_Fetch (BitVec.add ip 1#64) 8).run s = (.ok b,t))
    (m : In64BitMode t) (f : DecoderFeatures t) :
    (Decode_Legacy_1_Opcode_00 ip c).run s = (body ip c b).run t := by
  unfold body
  by_cases hr0 : b.extractLsb' 3 3 = 0#3
  · rw [ite_eq_left hr0]
    by_cases hm : b.extractLsb' 6 2 = 3#2
    · rw [ite_eq_left hm]
      unfold Decode_Legacy_1_Opcode_00
      decode_modrm_form s t ip read m f (selReg0 c b hm hr0)
    · rw [ite_eq_right hm]
      unfold Decode_Legacy_1_Opcode_00
      decode_modrm_form s t ip read m f (selMem0 c b hm hr0)
  rw [ite_eq_right hr0]
  by_cases hr1 : b.extractLsb' 3 3 = 1#3
  · rw [ite_eq_left hr1]
    by_cases hm : b.extractLsb' 6 2 = 3#2
    · rw [ite_eq_left hm]
      unfold Decode_Legacy_1_Opcode_00
      decode_modrm_form s t ip read m f (selReg1 c b hm hr1)
    · rw [ite_eq_right hm]
      unfold Decode_Legacy_1_Opcode_00
      decode_modrm_form s t ip read m f (selMem1 c b hm hr1)
  rw [ite_eq_right hr1]
  by_cases hr2 : b.extractLsb' 3 3 = 2#3
  · rw [ite_eq_left hr2]
    by_cases hm : b.extractLsb' 6 2 = 3#2
    · rw [ite_eq_left hm]
      unfold Decode_Legacy_1_Opcode_00
      decode_modrm_form s t ip read m f (selReg2 c b hm hr2)
    · rw [ite_eq_right hm]
      unfold Decode_Legacy_1_Opcode_00
      decode_modrm_form s t ip read m f (selMem2 c b hm hr2)
  rw [ite_eq_right hr2]
  by_cases hr3 : b.extractLsb' 3 3 = 3#3
  · rw [ite_eq_left hr3]
    by_cases hm : b.extractLsb' 6 2 = 3#2
    · rw [ite_eq_left hm]
      unfold Decode_Legacy_1_Opcode_00
      decode_modrm_form s t ip read m f (selReg3 c b hm hr3)
    · rw [ite_eq_right hm]
      unfold Decode_Legacy_1_Opcode_00
      decode_modrm_form s t ip read m f (selMem3 c b hm hr3)
  rw [ite_eq_right hr3]
  by_cases hr4 : b.extractLsb' 3 3 = 4#3
  · rw [ite_eq_left hr4]
    by_cases hm : b.extractLsb' 6 2 = 3#2
    · rw [ite_eq_left hm]
      unfold Decode_Legacy_1_Opcode_00
      decode_modrm_form s t ip read m f (selReg4 c b hm hr4)
    · rw [ite_eq_right hm]
      unfold Decode_Legacy_1_Opcode_00
      decode_modrm_form s t ip read m f (selMem4 c b hm hr4)
  rw [ite_eq_right hr4]
  by_cases hr5 : b.extractLsb' 3 3 = 5#3
  · rw [ite_eq_left hr5]
    by_cases hm : b.extractLsb' 6 2 = 3#2
    · rw [ite_eq_left hm]
      unfold Decode_Legacy_1_Opcode_00
      decode_modrm_form s t ip read m f (selReg5 c b hm hr5)
    · rw [ite_eq_right hm]
      unfold Decode_Legacy_1_Opcode_00
      decode_modrm_form s t ip read m f (selMem5 c b hm hr5)
  rw [ite_eq_right hr5]
  by_cases hr6 : b.extractLsb' 3 3 = 6#3
  · rw [ite_eq_left hr6]
    unfold Decode_Legacy_1_Opcode_00 reserved6
    spec_bind_rfl
    spec_bind_with read
    spec_bind_with m
    rw [selNone6 c b hr6]
    have s6 : (Runtime.sliceInclusive b 5 3 == 6) = true := by
      change (BitVec.extractLsb' 3 3 b == 6#3) = true
      rw [hr6]
      rfl
    have s7 : (Runtime.sliceInclusive b 5 3 == 7) = false := by
      change (BitVec.extractLsb' 3 3 b == 7#3) = false
      rw [hr6]
      rfl
    spec_run [In_64Bit_Mode => m]
    rw [s6,s7]
    cases (c.rep_prefix == 0 or c.rep_prefix == 243)
    all_goals first | rfl | (spec_bind_with m; rfl)
  rw [ite_eq_right hr6]
  have hr7 := reg7 b hr0 hr1 hr2 hr3 hr4 hr5 hr6
  unfold Decode_Legacy_1_Opcode_00
  spec_bind_rfl
  spec_bind_with read
  spec_bind_with m
  rw [selNone7 c b hr7]
  have s6 : (Runtime.sliceInclusive b 5 3 == 6) = false := by
    change (BitVec.extractLsb' 3 3 b == 6#3) = false
    rw [hr7]
    rfl
  have s7 : (Runtime.sliceInclusive b 5 3 == 7) = true := by
    change (BitVec.extractLsb' 3 3 b == 7#3) = true
    rw [hr7]
    rfl
  spec_run [In_64Bit_Mode => m]
  rw [s6,s7]
  first | rfl | (spec_bind_with m; rfl)

end SixDecode

variable [inst : Bindings] {i : Fin 16} {s : BusCpu} {c : Instruction_Context}
  {ip : Addr} {n j : Nat} {keep : Bool}

theorem Opcode.groupSix (op : Opcode i s true c ip 0x00 n j keep) (d : DecoderState inst i s)
    (extra : OperandState s) (gap : WordAt s.external.ram 0x1200018 0x00cf13000000ffff) :
    PathReplay i s := by
  have start : op.RunsForm j (Decode_Legacy_1_Opcode_00 ip c) := fun z v =>
    decodeLegacy1_run_of_opcode00 _ _ _ _ op.legacy.1.1.2.1 (d.mode.after v j) (op.read z v)
  have fail (z u : BusCpu) (e : Prefix.Error)
      (read : (Mem_Fetch (BitVec.add ip 1#64) 8).run z = (.error e,u)) :
      (Decode_Legacy_1_Opcode_00 ip c).run z = (.error e,u) := by
    unfold Decode_Legacy_1_Opcode_00
    spec_bind_rfl
    exact specM_bind_run_error _ _ read
  rcases op.modRM d _ start fail (SixDecode.body ip c) (SixDecode.selected ip c) with
    done | ⟨b,k,form⟩
  · exact done
  unfold SixDecode.body at form
  split at form
  · split at form
    · exact op.sldtRegister d gap k _ form
    · rename_i hm
      exact op.sldtMemory d extra gap k _ _ hm form
  split at form
  · split at form
    · exact op.strRegister d gap k _ form
    · rename_i hm
      exact op.strMemory d extra gap k _ _ hm form
  split at form
  · split at form
    · exact op.lldtRegister d gap k _ form
    · rename_i hm
      exact op.lldtMemory d gap k _ _ hm form
  split at form
  · split at form
    · exact op.ltrRegister d gap k _ form
    · rename_i hm
      exact op.ltrMemory d gap k _ _ hm form
  split at form
  · split at form
    · exact op.verRRegister d gap k _ form
    · rename_i hm
      exact op.verRMemory d extra gap k _ _ hm form
  split at form
  · split at form
    · exact op.verWRegister d gap k _ form
    · rename_i hm
      exact op.verWMemory d extra gap k _ _ hm form
  split at form
  · unfold SixDecode.reserved6 at form
    split at form
    · exact op.locked d k form
    · exact (op.stopsTotal d.ready (msg := "unimplemented feature: unselected instruction form")
        (by decide +kernel)
        (SixDecode.reserved6Stops (k := k) d.hardware.machine.env d.mode d.bytes ip c b) form).path
  · exact op.locked d k form

end Kernel.Proofs.Direct.UserInstr
