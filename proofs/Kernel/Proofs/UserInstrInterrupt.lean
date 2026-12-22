import Kernel.Proofs.UserInstrSoftware
import Kernel.Proofs.UserInstrInt1

namespace Kernel.Proofs.Direct.UserInstr
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open scoped X86.Machine.Hardware X86.Runtime.Syntax
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable [inst : Bindings] {i : Fin 16} {s z : BusCpu} {n j : Nat} {ip : Addr}
  {c : Instruction_Context} {keep : Bool} {x : BitVec 8}

private theorem decodeCC (s : BusCpu) (ip : Addr) (c : Instruction_Context)
    (m : In64BitMode s) (f : DecoderFeatures s) :
    (Decode_Legacy_0_Opcode_CC ip c).run s =
      (Instructions.INT3 (BitVec.add ip 1#64) c).run s := by
  unfold Decode_Legacy_0_Opcode_CC
  decoder_select s m f [] (show Select_Legacy_0_Opcode_CC c true 0 = .ok 1 from rfl)
  refine (specM_bind_run (liftM (Std.Bits.Add_int (n := 64) ip 1)) _ (s := s) rfl).trans ?_
  exact specM_bind_pure_unit_run _ s

private theorem dispatchCC (op : Opcode i s false c ip 0xCC n j keep)
    (m : In64BitMode (afterFetches z j)) (v : Prefix.Variant i s z) :
    (decoder false ip c).run (afterFetches z n) =
      some ((Decode_Legacy_0_Opcode_CC ip c).run (afterFetches z j)) := by
  change (Decode_Legacy_0 ip c).run (afterFetches z n) = _
  unfold Decode_Legacy_0
  rw [ite_eq_right (fun a => Bool.false_ne_true (op.legacy.1.1.2.1.symm.trans a))]
  rw [partialSpecM_liftTotal_bind_run _ _ (op.read z v)]
  rw [partialSpecM_liftTotal_bind_run _ _ m]
  rfl

private theorem decodeCD (s : BusCpu) (ip : Addr) (c : Instruction_Context)
    (m : In64BitMode s) (f : DecoderFeatures s) :
    (Decode_Legacy_0_Opcode_CD ip c).run s =
      (Instructions.INT_IMMb (BitVec.add ip 1#64) c).run s := by
  unfold Decode_Legacy_0_Opcode_CD
  decoder_select s m f [] (show Select_Legacy_0_Opcode_CD c true 0 = .ok 1 from rfl)
  refine (specM_bind_run (liftM (Std.Bits.Add_int (n := 64) ip 1)) _ (s := s) rfl).trans ?_
  exact specM_bind_pure_unit_run _ s

private theorem dispatchCD (op : Opcode i s false c ip 0xCD n j keep)
    (m : In64BitMode (afterFetches z j)) (v : Prefix.Variant i s z) :
    (decoder false ip c).run (afterFetches z n) =
      some ((Decode_Legacy_0_Opcode_CD ip c).run (afterFetches z j)) := by
  change (Decode_Legacy_0 ip c).run (afterFetches z n) = _
  unfold Decode_Legacy_0
  rw [ite_eq_right (fun a => Bool.false_ne_true (op.legacy.1.1.2.1.symm.trans a))]
  rw [partialSpecM_liftTotal_bind_run _ _ (op.read z v)]
  rw [partialSpecM_liftTotal_bind_run _ _ m]
  rfl

private theorem rawCC (h : UserFault.Ready inst i s) (n : Nat) (a : Addr)
    (unlocked : c.lock_prefix_present = false) :
    (Instructions.INT3 a c).run (afterFetches s n) =
      (.error (.raised (.Exception_Info (UserFault.protection 3))),softwareExit s n a 3) := by
  unfold Instructions.INT3 Instructions.Operations.INT3
  simp only [unlocked,Bool.false_eq_true,↓reduceIte]
  spec_bind_rfl
  spec_bind_rfl
  exact UserFault.software (h.fetched n a) (.inr rfl) (v := 3) (by decide) a

private theorem vector (h : UserFault.Ready inst i s) (byte : BitVec 8) :
    (Instructions.Operations.INT byte).run s =
      (.error (.raised (.Exception_Info (UserFault.protection (Runtime.Unsigned byte)))),
        UserFault.refused (UserFault.extZero s) (Runtime.Unsigned byte)) := by
  have range : 0 ≤ Runtime.Unsigned byte ∧ Runtime.Unsigned byte ≤ 255 := by
    have bound := byte.isLt
    unfold Runtime.Unsigned
    omega
  unfold Instructions.Operations.INT
  spec_bind_with (UserFault.mode h.access.machine)
  spec_bind_rfl
  spec_bind_rfl
  simp only [show (Execution_Mode.IA32e_Mode == .Virtual_8086_Mode) = false from rfl,
    HAnd.hAnd,AndOp.and,strictAnd,Bool.false_and,Bool.false_eq_true,↓reduceIte]
  spec_bind_rfl
  exact UserFault.software h (.inl rfl) range s.Next_IP

private theorem rawCD (h : UserFault.Ready inst i s) (j k : Nat) (a : Addr)
    (byte : BitVec 8) (read : (Mem_Fetch a 8).run (afterFetches s j) =
      (.ok byte,afterFetches s k)) (unlocked : c.lock_prefix_present = false) :
    (Instructions.INT_IMMb a c).run (afterFetches s j) =
      (.error (.raised (.Exception_Info (UserFault.protection (Runtime.Unsigned byte)))),
       softwareExit s k (BitVec.add a 1#64) (Runtime.Unsigned byte)) := by
  unfold Instructions.INT_IMMb
  spec_bind_with read
  simp only [unlocked,Bool.false_eq_true,↓reduceIte]
  spec_bind_rfl
  spec_bind_rfl
  exact vector (h.fetched k (BitVec.add a 1#64)) byte

theorem Opcode.int3 (op : Opcode i s false c ip 0xCC n j keep)
    (d : DecoderState inst i s) : PathReplay i s := by
  have decoded (z : BusCpu) (v : Prefix.Variant i s z) :
      (decoder false ip c).run (afterFetches z n) =
      some ((Instructions.INT3 (BitVec.add ip 1#64) c).run (afterFetches z j)) := by
    have m := d.mode.after v j
    rw [dispatchCC op m v,decodeCC _ _ _ m (features d.hardware.machine.env _)]
  cases lock : c.lock_prefix_present with
  | true =>
    refine (op.ud d.ready ?_).path
    intro z v
    rw [decoded z v]
    unfold Instructions.INT3
    rw [lock]
    rfl
  | false =>
    refine op.software d j (BitVec.add ip 1#64) 3 ?_
    intro z v ready
    rw [decoded z v,rawCC ready j _ lock]

theorem Opcode.intn (op : Opcode i s false c ip 0xCD n j keep)
    (d : DecoderState inst i s) : PathReplay i s := by
  let a := BitVec.add ip 1#64
  have decoded (z : BusCpu) (v : Prefix.Variant i s z) :
      (decoder false ip c).run (afterFetches z n) =
      some ((Instructions.INT_IMMb a c).run (afterFetches z j)) := by
    have m := d.mode.after v j
    rw [dispatchCD op m v,decodeCD _ _ _ m (features d.hardware.machine.env _)]
  obtain ⟨r,k,f,read⟩ := d.bytes.fetch (n := j) a
  cases r with
  | error e =>
    obtain ⟨info,rfl,hw⟩ := f e rfl
    refine (FullReplay.fault d.ready k info (hw.imp_right Or.inl) ?_).path
    intro z v
    apply op.error v
    rw [decoded z v]
    unfold Instructions.INT_IMMb
    exact congrArg some (specM_bind_run_error _ _ (read z v))
  | ok byte =>
    cases lock : c.lock_prefix_present with
    | true =>
      refine (FullReplay.fault d.ready k ⟨UD_Exception,0,0⟩ (.inr (.inr rfl)) ?_).path
      intro z v
      apply op.error v
      rw [decoded z v]
      unfold Instructions.INT_IMMb
      rw [specM_bind_run _ _ (read z v),lock]
      rfl
    | false =>
      refine op.software d k (BitVec.add a 1#64) (Runtime.Unsigned byte) ?_
      intro z v ready
      rw [decoded z v,rawCD ready j k a byte (read z v) lock]

def interruptPrimary : List (BitVec 8) := [0xcc,0xcd,0xf1]

theorem Opcode.interrupts (op : Opcode i s false c ip x n j keep)
    (d : DecoderState inst i s) (member : x ∈ interruptPrimary) : PathReplay i s := by
  simp only [interruptPrimary,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl
  · exact op.int3 d
  · exact op.intn d
  · exact (op.int1 d).path

end Kernel.Proofs.Direct.UserInstr
