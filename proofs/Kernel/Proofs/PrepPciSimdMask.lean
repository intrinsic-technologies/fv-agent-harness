import Kernel.Proofs.PrepPciSimdMaskReg

namespace Kernel.Proofs.Direct.UserInstr
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open scoped X86.Machine.Hardware X86.Runtime.Syntax
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 360000
set_option backward.isDefEq.lazyWhnfCore false
set_option pp.structureInstances false

variable [inst : Bindings] {i : Fin 16} {s t : BusCpu} {ip : Addr} {c : Instruction_Context}
  {n j k : Nat} {b : BitVec 8} {keep : Bool}

def Fx.unselected : Prefix.Error :=
  .externalFailure "unimplemented feature: unselected instruction form"

theorem Opcode.floatInvalid {x : BitVec 8} (op : Opcode i s true c ip x n j keep)
    (d : DecoderState inst i s) (k : Nat) (fault : Bool)
    (run : ∀ z, Prefix.Variant i s z → (decoder true ip c).run (afterFetches z n) =
      some (.error (if fault then Prefix.ud else Fx.unselected),afterFetches z k)) :
    PathReplay i s := by
  cases fault with
  | true => exact op.locked d k run
  | false =>
    refine FullReplay.path (.gap (msg := "unimplemented feature: unselected instruction form")
      (by decide +kernel) k ?_)
    intro z v
    exact op.error v (run z v)

private def maskReject (c : Instruction_Context) (b : Runtime.Bits 8) : Bool :=
  if (b[7:6] != 0b11 and (true and not c.osz_prefix_present and c.rep_prefix == 0)) then true
  else if (b[7:6] != 0b11 and (true and c.osz_prefix_present and c.rep_prefix == 0)) then true
  else (b[7:6] != 0b11 and (true and (c.rep_prefix == 242 or c.rep_prefix == 243)))

private theorem maskMemory (mode : In64BitMode t) (f : DecoderFeatures t)
    (read : (Mem_Fetch (BitVec.add ip 1#64) 8).run s = (.ok b,t))
    (md : b.extractLsb' 6 2 ≠ 3#2) (c : Instruction_Context) :
    (Decode_Legacy_1_Opcode_50 ip c).run s =
      (.error (if maskReject c b then Prefix.ud
        else Fx.unselected),t) := by
  have sel (p q : Bool) : Select_Legacy_1_Opcode_50 c true p q b = .ok 0 := by
    simp [Select_Legacy_1_Opcode_50,x86_runtime,pure,Except.pure,md,HAnd.hAnd,AndOp.and,strictAnd]
  unfold Decode_Legacy_1_Opcode_50
  spec_bind_rfl
  spec_bind_with read
  decoder_select t mode f [] sel
  simp only [Int.reduceBEq,Bool.false_eq_true,↓reduceIte]
  spec_bind_with mode
  unfold maskReject
  split
  · rfl
  · spec_bind_with mode
    split
    · rfl
    · spec_bind_with mode
      split <;> rfl

theorem Fx.ModByte.mask (read : Fx.ModByte i s ip j k b)
    (op : Opcode i s true c ip 0x50 n j keep) (d : DecoderState inst i s) : PathReplay i s := by
  by_cases md : b.extractLsb' 6 2 = 3
  · exact read.maskReg op d md
  refine op.floatInvalid d k (maskReject c b) ?_
  intro z v
  change (Decode_Legacy_1 ip c).run _ = _
  rw [decodeLegacy1_run_of_opcode50 _ _ ip c op.legacy.1.1.2.1 (d.mode.after v j) (op.read z v)]
  exact congrArg some (maskMemory (d.mode.after v k) (features d.hardware.machine.env _) (read z v) md c)

end Kernel.Proofs.Direct.UserInstr
