import Kernel.Proofs.PrepMsrUserInstrBitImm
import Kernel.Proofs.UserInstrPrefetch
import X86Proofs.Step.Decode.Legacy1OpcodeBA

namespace Kernel.Proofs.Direct.UserInstr.BitForm
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open scoped X86.Machine.Hardware X86.Runtime.Syntax
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000
set_option backward.isDefEq.lazyWhnfCore false
set_option pp.structureInstances false

variable [inst : Bindings] {i : Fin 16} {s : BusCpu} {n j k : Nat}
  {ip : Addr} {c : Instruction_Context} {keep : Bool}

def immKind (r : BitVec 3) : Option (Option Edit) :=
  if r = 4 then some none else if r = 5 then some (some .set) else
    if r = 6 then some (some .reset) else if r = 7 then some (some .flip) else none

def immediate (kind : Option Edit) (ip : Addr) (c : Instruction_Context) (b : BitVec 8) :
    Prefix.SM Unit :=
  if b.extractLsb' 6 2 = 3#2 then regImm kind (BitVec.add ip 2#64) c (b.extractLsb' 0 3)
  else memImm kind c.lock_prefix_present (BitVec.add ip 2#64) c
    (b.extractLsb' 6 2) (b.extractLsb' 0 3)

def bodyBA (ip : Addr) (c : Instruction_Context) (b : BitVec 8) : Prefix.SM Unit :=
  match immKind (b.extractLsb' 3 3) with
  | none => liftM Report_Invalid_Opcode
  | some kind => immediate kind ip c b

private theorem reserved (ip : Addr) (c : Instruction_Context) (s t : BusCpu) (b : BitVec 8)
    (read : (Mem_Fetch (BitVec.add ip 1#64) 8).run s = (.ok b,t))
    (m : In64BitMode t)
    (small : b.extractLsb' 3 3 = 0#3 ∨ b.extractLsb' 3 3 = 1#3 ∨
      b.extractLsb' 3 3 = 2#3 ∨ b.extractLsb' 3 3 = 3#3) :
    (Decode_Legacy_1_Opcode_BA ip c).run s = (.error Prefix.ud,t) := by
  have sel : Select_Legacy_1_Opcode_BA c true b = .ok 0 := by
    rcases small with h|h|h|h <;>
      simp [Select_Legacy_1_Opcode_BA,x86_runtime,pure,Except.pure,h,HAnd.hAnd,AndOp.and,strictAnd]
  unfold Decode_Legacy_1_Opcode_BA
  spec_bind_rfl
  spec_bind_with read
  spec_bind_with m
  rw [sel]
  spec_bind_rfl
  simp only [Int.reduceBEq,Bool.false_eq_true,↓reduceIte]
  rw [show Runtime.sliceInclusive b 5 3 = b.extractLsb' 3 3 from rfl]
  rcases small with h|h|h|h <;> rw [h] <;> spec_run [In_64Bit_Mode => m]

private theorem valid4 (ip : Addr) (c : Instruction_Context) (s t : BusCpu) (b : BitVec 8)
    (read : (Mem_Fetch (BitVec.add ip 1#64) 8).run s = (.ok b,t))
    (m : In64BitMode t) (f : DecoderFeatures t) (r : b.extractLsb' 3 3 = 4#3) :
    (Decode_Legacy_1_Opcode_BA ip c).run s = (immediate none ip c b).run t := by
  unfold immediate
  split
  · rename_i md
    exact decodeLegacy1OpcodeBA_run_of_r4_register s t ip c b md r m f read
  · rename_i md
    exact decodeLegacy1OpcodeBA_run_of_r4_memory s t ip c b md r m f read

private theorem valid5 (ip : Addr) (c : Instruction_Context) (s t : BusCpu) (b : BitVec 8)
    (read : (Mem_Fetch (BitVec.add ip 1#64) 8).run s = (.ok b,t))
    (m : In64BitMode t) (f : DecoderFeatures t) (r : b.extractLsb' 3 3 = 5#3) :
    (Decode_Legacy_1_Opcode_BA ip c).run s = (immediate (some .set) ip c b).run t := by
  unfold immediate
  split
  · rename_i md
    exact decodeLegacy1OpcodeBA_run_of_r5_register s t ip c b md r m f read
  · rename_i md
    cases lock : c.lock_prefix_present
    · exact decodeLegacy1OpcodeBA_run_of_r5_memory s t ip c b md r lock m f read
    · exact decodeLegacy1OpcodeBA_run_of_r5_memory_lock s t ip c b md r lock m f read

private theorem valid6 (ip : Addr) (c : Instruction_Context) (s t : BusCpu) (b : BitVec 8)
    (read : (Mem_Fetch (BitVec.add ip 1#64) 8).run s = (.ok b,t))
    (m : In64BitMode t) (f : DecoderFeatures t) (r : b.extractLsb' 3 3 = 6#3) :
    (Decode_Legacy_1_Opcode_BA ip c).run s = (immediate (some .reset) ip c b).run t := by
  unfold immediate
  split
  · rename_i md
    exact decodeLegacy1OpcodeBA_run_of_r6_register s t ip c b md r m f read
  · rename_i md
    cases lock : c.lock_prefix_present
    · exact decodeLegacy1OpcodeBA_run_of_r6_memory s t ip c b md r lock m f read
    · exact decodeLegacy1OpcodeBA_run_of_r6_memory_lock s t ip c b md r lock m f read

private theorem valid7 (ip : Addr) (c : Instruction_Context) (s t : BusCpu) (b : BitVec 8)
    (read : (Mem_Fetch (BitVec.add ip 1#64) 8).run s = (.ok b,t))
    (m : In64BitMode t) (f : DecoderFeatures t) (r : b.extractLsb' 3 3 = 7#3) :
    (Decode_Legacy_1_Opcode_BA ip c).run s = (immediate (some .flip) ip c b).run t := by
  unfold immediate
  split
  · rename_i md
    exact decodeLegacy1OpcodeBA_run_of_r7_register s t ip c b md r m f read
  · rename_i md
    cases lock : c.lock_prefix_present
    · exact decodeLegacy1OpcodeBA_run_of_r7_memory s t ip c b md r lock m f read
    · exact decodeLegacy1OpcodeBA_run_of_r7_memory_lock s t ip c b md r lock m f read

theorem decodeBA (ip : Addr) (c : Instruction_Context) (s t : BusCpu) (b : BitVec 8)
    (read : (Mem_Fetch (BitVec.add ip 1#64) 8).run s = (.ok b,t))
    (m : In64BitMode t) (f : DecoderFeatures t) :
    (Decode_Legacy_1_Opcode_BA ip c).run s = (bodyBA ip c b).run t := by
  unfold bodyBA
  rcases modrmRegCases (b.extractLsb' 3 3) with r|r|r|r|r|r|r|r <;> rw [r]
  · exact reserved ip c s t b read m (.inl r)
  · exact reserved ip c s t b read m (.inr (.inl r))
  · exact reserved ip c s t b read m (.inr (.inr (.inl r)))
  · exact reserved ip c s t b read m (.inr (.inr (.inr r)))
  · exact valid4 ip c s t b read m f r
  · exact valid5 ip c s t b read m f r
  · exact valid6 ip c s t b read m f r
  · exact valid7 ip c s t b read m f r

theorem opBA (op : Opcode i s true c ip 0xBA n j keep) (d : DecoderState inst i s)
    (extra : OperandState s) : PathReplay i s := by
  have dispatch : op.RunsForm j (Decode_Legacy_1_Opcode_BA ip c) := fun z v =>
    decodeLegacy1_run_of_opcodeBA _ _ _ _ op.legacy.1.1.2.1 (d.mode.after v j) (op.read z v)
  have fail (z u : BusCpu) (e : Prefix.Error)
      (read : (Mem_Fetch (BitVec.add ip 1#64) 8).run z = (.error e,u)) :
      (Decode_Legacy_1_Opcode_BA ip c).run z = (.error e,u) := by
    unfold Decode_Legacy_1_Opcode_BA
    spec_bind_rfl
    exact specM_bind_run_error _ _ read
  rcases op.modRM d _ dispatch fail (bodyBA ip c) (decodeBA ip c) with done | ⟨b,k,form⟩
  · exact done
  unfold bodyBA at form
  split at form
  · exact op.locked d k form
  · rename_i kind _
    unfold immediate at form
    split at form
    · exact Accepts.regImm (op := op) (k := k) d kind _ form
    · rename_i hm
      exact Accepts.memImm (op := op) (k := k) d extra kind c.lock_prefix_present _ _ hm form

end Kernel.Proofs.Direct.UserInstr.BitForm
