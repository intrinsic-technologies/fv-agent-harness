import Kernel.Proofs.FxStateUserInstrMod
import Kernel.Proofs.UserInstrImmByte

namespace Kernel.Proofs.Direct.UserInstr
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option backward.isDefEq.lazyWhnfCore false

def fxFloat : List (BitVec 8) :=
  [0x50,0x51,0x52,0x53,0x54,0x55,0x56,0x57,
   0x58,0x59,0x5A,0x5B,0x5C,0x5D,0x5E,0x5F]

variable [inst : Bindings] {i : Fin 16} {s z : BusCpu} {ip : Addr} {c : Instruction_Context}
  {n j k : Nat} {x : BitVec 8} {keep : Bool}

set_option hygiene false in
local macro "float_fetch_error" dispatch:ident action:ident : tactic => `(tactic| (
  rw [$dispatch _ _ ip c op.legacy.1.1.2.1 (d.mode.after v j) (op.read z v)]
  apply congrArg some
  unfold $action
  refine (specM_bind_run (liftM (Std.Bits.Add_int (n := 64) ip 1)) _
    (s := afterFetches z j) rfl).trans ?_
  exact specM_bind_run_error _ _ read))

private theorem floatFetchError (op : Opcode i s true c ip x n j keep)
    (d : DecoderState inst i s) (member : x ∈ fxFloat) (v : Prefix.Variant i s z)
    {err : Prefix.Error} (read : (Mem_Fetch (BitVec.add ip 1#64) 8).run (afterFetches z j) =
      (.error err,afterFetches z k)) :
    (decoder true ip c).run (afterFetches z n) = some (.error err,afterFetches z k) := by
  change (Decode_Legacy_1 ip c).run _ = _
  simp only [fxFloat,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · float_fetch_error decodeLegacy1_run_of_opcode50 Decode_Legacy_1_Opcode_50
  · float_fetch_error decodeLegacy1_run_of_opcode51 Decode_Legacy_1_Opcode_51
  · float_fetch_error decodeLegacy1_run_of_opcode52 Decode_Legacy_1_Opcode_52
  · float_fetch_error decodeLegacy1_run_of_opcode53 Decode_Legacy_1_Opcode_53
  · float_fetch_error decodeLegacy1_run_of_opcode54 Decode_Legacy_1_Opcode_54
  · float_fetch_error decodeLegacy1_run_of_opcode55 Decode_Legacy_1_Opcode_55
  · float_fetch_error decodeLegacy1_run_of_opcode56 Decode_Legacy_1_Opcode_56
  · float_fetch_error decodeLegacy1_run_of_opcode57 Decode_Legacy_1_Opcode_57
  · float_fetch_error decodeLegacy1_run_of_opcode58 Decode_Legacy_1_Opcode_58
  · float_fetch_error decodeLegacy1_run_of_opcode59 Decode_Legacy_1_Opcode_59
  · float_fetch_error decodeLegacy1_run_of_opcode5A Decode_Legacy_1_Opcode_5A
  · float_fetch_error decodeLegacy1_run_of_opcode5B Decode_Legacy_1_Opcode_5B
  · float_fetch_error decodeLegacy1_run_of_opcode5C Decode_Legacy_1_Opcode_5C
  · float_fetch_error decodeLegacy1_run_of_opcode5D Decode_Legacy_1_Opcode_5D
  · float_fetch_error decodeLegacy1_run_of_opcode5E Decode_Legacy_1_Opcode_5E
  · float_fetch_error decodeLegacy1_run_of_opcode5F Decode_Legacy_1_Opcode_5F

theorem Opcode.floatMod (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s)
    (member : x ∈ fxFloat) :
    PathReplay i s ∨ ∃ b k, Fx.ModByte i s ip j k b := by
  obtain ⟨r,k,fault,read⟩ := d.bytes.fetch (n := j) (BitVec.add ip 1#64)
  cases r with
  | ok b => exact .inr ⟨b,k,read⟩
  | error e =>
    refine .inl (op.fetchError d k (fault e rfl) ?_)
    intro z v
    exact floatFetchError op d member v (read z v)

end Kernel.Proofs.Direct.UserInstr
