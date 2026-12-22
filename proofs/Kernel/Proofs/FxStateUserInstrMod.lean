import Kernel.Proofs.FxStateUserInstr9B

namespace Kernel.Proofs.Direct.UserInstr
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
set_option backward.isDefEq.lazyWhnfCore false

variable [inst : Bindings] {i : Fin 16} {s z : BusCpu} {ip : Addr} {c : Instruction_Context}
  {n j k : Nat} {x : BitVec 8} {keep : Bool}

def Fx.ModByte (i : Fin 16) (s : BusCpu) (ip : Addr) (j k : Nat) (b : BitVec 8) : Prop :=
  ∀ z, Prefix.Variant i s z →
    (Mem_Fetch (BitVec.add ip 1#64) 8).run (afterFetches z j) = (.ok b,afterFetches z k)

set_option hygiene false in
local macro "fx_fetch_error" dispatch:ident action:ident : tactic => `(tactic| (
  rw [$dispatch _ _ _ _ op.legacy.1.1.2.1 (op.read z v) (d.mode.after v j)]
  apply congrArg some
  unfold $action
  refine (specM_bind_run (liftM (Std.Bits.Add_int (n := 64) ip 1)) _
    (s := afterFetches z j) rfl).trans ?_
  exact specM_bind_run_error _ _ read))

private theorem failed_modrm (op : Opcode i s false c ip x n j keep)
    (d : DecoderState inst i s) (member : x ∈ fxPrimary.tail) (v : Prefix.Variant i s z)
    {err : Prefix.Error} (read : (Mem_Fetch (BitVec.add ip 1#64) 8).run (afterFetches z j) =
      (.error err,afterFetches z k)) :
    (decoder false ip c).run (afterFetches z n) = some (.error err,afterFetches z k) := by
  change (Decode_Legacy_0 ip c).run _ = _
  simp only [fxPrimary,List.tail_cons,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · fx_fetch_error decodeLegacy0_run_of_opcodeD8 Decode_Legacy_0_Opcode_D8
  · rw [decodeLegacy0_run_of_opcodeD9 _ _ _ _ op.legacy.1.1.2.1 (op.read z v) (d.mode.after v j)]
    unfold Decode_Legacy_0_Opcode_D9
    refine (partialSpecM_bind_run (liftM (Std.Bits.Add_int (n := 64) ip 1)) _
      (s := afterFetches z j) rfl).trans ?_
    exact partialSpecM_bind_run_error _ _ (congrArg some read)
  · fx_fetch_error decodeLegacy0_run_of_opcodeDA Decode_Legacy_0_Opcode_DA
  · fx_fetch_error decodeLegacy0_run_of_opcodeDB Decode_Legacy_0_Opcode_DB
  · fx_fetch_error decodeLegacy0_run_of_opcodeDC Decode_Legacy_0_Opcode_DC
  · fx_fetch_error decodeLegacy0_run_of_opcodeDD Decode_Legacy_0_Opcode_DD
  · fx_fetch_error decodeLegacy0_run_of_opcodeDE Decode_Legacy_0_Opcode_DE
  · fx_fetch_error decodeLegacy0_run_of_opcodeDF Decode_Legacy_0_Opcode_DF

theorem Opcode.x87Mod (op : Opcode i s false c ip x n j keep)
    (d : DecoderState inst i s) (member : x ∈ fxPrimary) :
    PathReplay i s ∨ (x ∈ fxPrimary.tail ∧ ∃ b k, Fx.ModByte i s ip j k b) := by
  rcases List.mem_cons.mp member with rfl | rest
  · exact .inl (op.fxWait d)
  obtain ⟨r,k,fault,read⟩ := d.bytes.fetch (n := j) (BitVec.add ip 1#64)
  cases r with
  | ok b => exact .inr ⟨rest,b,k,read⟩
  | error e =>
    obtain ⟨info,rfl,vec⟩ := fault e rfl
    refine .inl (FullReplay.path (.fault d.ready k info (vec.imp_right Or.inl) ?_))
    intro z v
    exact op.error v (failed_modrm op d rest v (read z v))

end Kernel.Proofs.Direct.UserInstr
