import Kernel.Proofs.UserInstrMemory
import Kernel.Proofs.UserInstrAddress

namespace Kernel.Proofs.Direct.UserInstr
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open scoped X86.Machine.Hardware X86.Runtime.Syntax
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable [inst : Bindings] {i : Fin 16} {s z t : BusCpu} {n j : Nat} {ip : Addr}
  {c : Instruction_Context} {keep esc : Bool} {x : BitVec 8}

def invalidState (s : BusCpu) (c : Instruction_Context) (a : Addr) : BusCpu :=
  if c.lock_prefix_present then s else {s with Next_IP := a}

theorem Opcode.invalidAt (op : Opcode i s esc c ip x n j keep) (d : DecoderState inst i s)
    (k : Nat) (a : Addr) (run : ∀ z, Prefix.Variant i s z →
      (decoder esc ip c).run (afterFetches z n) =
        some (.error Prefix.ud,invalidState (afterFetches z k) c a)) : FullReplay i s := by
  let u := Regs.linear s (if c.lock_prefix_present then s.Next_IP else a) s.RFLAGS
  let e : MemEffect := ⟨(afterFetches s k).oracle,[],[]⟩
  refine op.memoryException d u (.refl _) e (fun _ h => by cases h) ⟨UD_Exception,0,0⟩
    (by unfold UserFault.Hardware; decide) (by decide) ?_
  intro z v
  rw [run z v]
  obtain ⟨_,_,_,_,rfl⟩ := v
  cases lock : c.lock_prefix_present <;>
    simp only [invalidState,u,lock,Bool.false_eq_true,↓reduceIte] <;> rfl

private theorem decodeUD (s : BusCpu) (ip : Addr) (c : Instruction_Context)
    (m : In64BitMode s) (f : DecoderFeatures s) :
    (Decode_Legacy_1_Opcode_0B ip c).run s =
      (.error Prefix.ud,invalidState s c (BitVec.add ip 1#64)) := by
  unfold Decode_Legacy_1_Opcode_0B
  decoder_select s m f [] (show Select_Legacy_1_Opcode_0B c true 0 = .ok 1 from rfl)
  refine (specM_bind_run (liftM (Std.Bits.Add_int (n := 64) ip 1)) _ (s := s) rfl).trans ?_
  refine (specM_bind_pure_unit_run _ s).trans ?_
  unfold Instructions.UD2 invalidState
  cases c.lock_prefix_present <;> rfl

theorem Opcode.udSimple (op : Opcode i s esc c ip x n j keep)
    (d : DecoderState inst i s) (which : x = if esc then 0x0b else 0xd6) :
    PathReplay i s := by
  subst x
  refine (op.invalidAt d j (BitVec.add ip 1#64) ?_).path
  intro z v
  have m := d.mode.after v j
  rw [← decodeUD _ _ _ m (features d.hardware.machine.env _)]
  cases esc
  all_goals
    simp only [decoder,Bool.false_eq_true,↓reduceIte]
    first | unfold Decode_Legacy_0 | unfold Decode_Legacy_1
    rw [ite_eq_right (fun a => Bool.false_ne_true (op.legacy.1.1.2.1.symm.trans a))]
    rw [partialSpecM_liftTotal_bind_run _ _ (op.read z v)]
    rw [partialSpecM_liftTotal_bind_run _ _ m]
    rfl

private theorem dispatchUD1 (op : Opcode i s true c ip x n j keep)
    (m : In64BitMode (afterFetches z j)) (v : Prefix.Variant i s z)
    (which : x = 0xb9 ∨ x = 0xff) :
    (decoder true ip c).run (afterFetches z n) =
      some ((Decode_Legacy_1_Opcode_B9 ip c).run (afterFetches z j)) := by
  change (Decode_Legacy_1 ip c).run (afterFetches z n) = _
  unfold Decode_Legacy_1
  rw [ite_eq_right (fun a => Bool.false_ne_true (op.legacy.1.1.2.1.symm.trans a))]
  rw [partialSpecM_liftTotal_bind_run _ _ (op.read z v)]
  rw [partialSpecM_liftTotal_bind_run _ _ m]
  rcases which with rfl | rfl <;> rfl

omit inst in
private theorem selectUD1 (c : Instruction_Context) (b : BitVec 8) :
    Select_Legacy_1_Opcode_B9 c true b =
      .ok (if b.extractLsb' 6 2 = 3 then 1 else 2) := by
  simp only [Select_Legacy_1_Opcode_B9,sliceInclusive_eq,bitSlice_get_bitVec,
    Int.reduceToNat,Int.reduceSub,Int.reduceAdd]
  have select : ∀ m : BitVec 2,
      (if (m == 3 and true) = true then pure 1
        else if (m != 3 and true) = true then pure 2 else pure 0) =
        (Except.ok (if m = 3 then 1 else 2) : Except (Runtime.Error Empty) Int) := by
    intro m
    have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by revert m; decide
    rcases hm with rfl | rfl | rfl | rfl <;> rfl
  exact select (b.extractLsb' 6 2)

private theorem decodeUD1 (c : Instruction_Context) (b : BitVec 8)
    (read : (Mem_Fetch (BitVec.add ip 1#64) 8).run s = (.ok b,t)) (m : In64BitMode t) :
    (Decode_Legacy_1_Opcode_B9 ip c).run s =
      (if b.extractLsb' 6 2 = 3 then
        Instructions.UD1_GPR32_GPR32 (BitVec.add ip 2#64) c (b.extractLsb' 3 3) (b.extractLsb' 0 3)
      else
        Instructions.UD1_GPR32_MEMd (BitVec.add ip 2#64) c (b.extractLsb' 6 2)
          (b.extractLsb' 3 3) (b.extractLsb' 0 3)).run t := by
  unfold Decode_Legacy_1_Opcode_B9
  spec_bind_rfl
  spec_bind_with read
  spec_bind_with m
  rw [selectUD1]
  by_cases h : b.extractLsb' 6 2 = 3
  all_goals
    simp only [h,↓reduceIte]
    spec_bind_rfl
    spec_bind_rfl
    exact specM_bind_pure_unit_run _ _

omit inst in
private theorem udReg (m : In64BitMode s) (c : Instruction_Context) (reg rm : BitVec 3) :
    (Instructions.UD1_GPR32_GPR32 ip c reg rm).run s =
      (.error Prefix.ud,invalidState s c ip) := by
  unfold Instructions.UD1_GPR32_GPR32
  spec_bind_with (readGPR32_run _ _ m)
  spec_bind_with (readGPR32_run _ _ m)
  unfold invalidState
  cases c.lock_prefix_present <;> rfl

private theorem udMem (m : In64BitMode t) (legacy : Prefix.Legacy z c)
    (mod : BitVec 2) (reg rm : BitVec 3) (off : Addr) (seg : Segment) (next : Addr)
    (rip rsp : Bool)
    (ea : (Effective_Address c.address_size c mod rm 1 ip).run s =
      (.ok (off,seg,next,rip,rsp),t)) :
    (Instructions.UD1_GPR32_MEMd ip c mod reg rm).run s =
      (.error Prefix.ud,invalidState t c next) := by
  unfold Instructions.UD1_GPR32_MEMd
  spec_bind_with ea
  spec_bind_with (readGPR32_run _ _ m)
  rcases legacy.address with w | w
  · rw [w,handleRIPRelativeAddress32_run]
    spec_bind_rfl
    unfold invalidState
    cases c.lock_prefix_present <;> rfl
  · rw [w,handleRIPRelativeAddress64_run]
    spec_bind_rfl
    unfold invalidState
    cases c.lock_prefix_present <;> rfl

theorem Opcode.udModRM (op : Opcode i s true c ip x n j keep)
    (d : DecoderState inst i s) (which : x = 0xb9 ∨ x = 0xff) : PathReplay i s := by
  obtain ⟨r,k,f,read⟩ := d.bytes.fetch (n := j) (BitVec.add ip 1#64)
  cases r with
  | error e =>
    obtain ⟨info,rfl,hw⟩ := f e rfl
    refine (FullReplay.fault d.ready k info (hw.imp_right Or.inl) ?_).path
    intro z v
    apply op.error v
    rw [dispatchUD1 op (d.mode.after v j) v which]
    apply congrArg some
    unfold Decode_Legacy_1_Opcode_B9
    spec_bind_rfl
    exact specM_bind_run_error _ _ (read z v)
  | ok b =>
    have decoded (z : BusCpu) (v : Prefix.Variant i s z) :=
      (dispatchUD1 op (d.mode.after v j) v which).trans
        (congrArg some (decodeUD1 c b (read z v) (d.mode.after v k)))
    by_cases h : b.extractLsb' 6 2 = 3
    · refine (op.invalidAt d k (BitVec.add ip 2#64) ?_).path
      intro z v
      rw [decoded z v,ite_eq_left h,udReg (d.mode.after v k)]
    obtain ⟨a,l,af,_,ea⟩ := d.address op.legacy k (BitVec.add ip 2#64)
      (b.extractLsb' 6 2) (b.extractLsb' 0 3) 1 h
    cases a with
    | error e =>
      obtain ⟨info,rfl,hw⟩ := af e rfl
      refine (FullReplay.fault d.ready l info (hw.imp_right Or.inl) ?_).path
      intro z v
      apply op.error v
      rw [decoded z v,ite_eq_right h]
      unfold Instructions.UD1_GPR32_MEMd
      exact congrArg some (specM_bind_run_error _ _ (ea z v))
    | ok p =>
      obtain ⟨off,seg,next,rip,rsp⟩ := p
      refine (op.invalidAt d l next ?_).path
      intro z v
      rw [decoded z v,ite_eq_right h,udMem (d.mode.after v l) op.legacy _ _ _ _ _ _ _ _ (ea z v)]

end Kernel.Proofs.Direct.UserInstr
