import Kernel.Proofs.UserAccessMoves
import Kernel.Proofs.UserInstrOperandState
import Kernel.Proofs.PrepMsrUserInstrBitDispatch
import X86Proofs.Step.Escape
import X86Proofs.Step.Decode.Legacy1OpcodeA4
import X86Proofs.Step.Decode.Legacy1OpcodeA5
import X86Proofs.Step.Decode.Legacy1OpcodeAC
import X86Proofs.Step.Decode.Legacy1OpcodeAD

namespace Kernel.Proofs.Direct.UserInstr.DoubleShift
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec UserAccess
open BitForm
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000
set_option backward.isDefEq.lazyWhnfCore false
set_option pp.structureInstances false

variable [inst : Bindings] {w : Int} {i : Fin 16} {s : BusCpu} {n j k : Nat}
  {ip : Addr} {c : Instruction_Context} {keep : Bool} {byte : BitVec 8}
  {op : Opcode i s true c ip byte n j keep}

omit inst in
theorem immCanonical {p : Addr} (low : ip.toNat < 2^46)
    (adv : Prefix.Advanced (BitVec.add ip 2#64) p) :
    Canonical (BitVec.add p 1#64) := by
  obtain ⟨l,le,rfl⟩ := adv
  have h := Canonical.next low (k := 2+l+1) (by omega)
  rw [BitVec.ofNat_add,BitVec.ofNat_add,← BitVec.add_assoc,← BitVec.add_assoc] at h
  exact h

omit inst in
theorem atModRM : Prefix.Advanced (BitVec.add ip 2#64) (BitVec.add ip 2#64) :=
  ⟨0,by decide,by simp⟩

omit inst in
theorem readsCL (k : Nat) : Prefix.Reads i s k (CL : Prefix.SM (BitVec 8)) := by
  refine ⟨.ok (s.GPR[gprIndex 1].setWidth 8),k,(by intro _ e; cases e),?_⟩
  intro z v
  rw [cl_run,v.gpr k]

theorem registerImm (d : DecoderState inst i s) (a : Addr) (can : Canonical (BitVec.add a 1#64))
    (kind : Option Edit) (r : BitVec 5) (size : Size w) (x y : Runtime.Bits w) :
    Accepts op k (do
      Next_IP.assign (← Std.Bits.Add_int (n := 64) a 1)
      regTail kind r w x y) := by
  intro form
  refine regResult op d k _ can kind r size x y ?_
  intro z v
  rw [form z v]
  exact congrArg some (finishImm a _ _)

theorem shldRegImm (d : DecoderState inst i s) (reg rm : BitVec 3) :
    Accepts op k (Instructions.SHLD_GPRv_GPRv_IMMb (BitVec.add ip 2#64) c reg rm) := by
  unfold Instructions.SHLD_GPRv_GPRv_IMMb
  refine Accepts.gpr d _ _ ?_
  intro x l
  refine Accepts.gpr d _ _ ?_
  intro y m
  refine Accepts.read d _ _ (d.fetch _ 8 (.inl rfl)) ?_
  intro cnt q
  refine Accepts.guard d _ _ ?_
  exact registerImm d _ (immCanonical (op.low d) atModRM) (some (.left cnt)) (dst c rm)
    op.legacy.operand x y

theorem shrdRegImm (d : DecoderState inst i s) (reg rm : BitVec 3) :
    Accepts op k (Instructions.SHRD_GPRv_GPRv_IMMb (BitVec.add ip 2#64) c reg rm) := by
  unfold Instructions.SHRD_GPRv_GPRv_IMMb
  refine Accepts.gpr d _ _ ?_
  intro x l
  refine Accepts.gpr d _ _ ?_
  intro y m
  refine Accepts.read d _ _ (d.fetch _ 8 (.inl rfl)) ?_
  intro cnt q
  refine Accepts.guard d _ _ ?_
  exact registerImm d _ (immCanonical (op.low d) atModRM) (some (.right cnt)) (dst c rm)
    op.legacy.operand x y

theorem shldRegCL (d : DecoderState inst i s) (reg rm : BitVec 3) :
    Accepts op k (Instructions.SHLD_GPRv_GPRv_CL (BitVec.add ip 2#64) c reg rm) := by
  unfold Instructions.SHLD_GPRv_GPRv_CL
  refine Accepts.gpr d _ _ ?_
  intro x l
  refine Accepts.gpr d _ _ ?_
  intro y m
  refine Accepts.read d _ _ (readsCL _) ?_
  intro cnt q
  refine Accepts.guard d _ _ ?_
  exact Accepts.register d _ (Canonical.next (op.low d) (k := 2) (by decide))
    (some (.left cnt)) (dst c rm) op.legacy.operand x y

theorem shrdRegCL (d : DecoderState inst i s) (reg rm : BitVec 3) :
    Accepts op k (Instructions.SHRD_GPRv_GPRv_CL (BitVec.add ip 2#64) c reg rm) := by
  unfold Instructions.SHRD_GPRv_GPRv_CL
  refine Accepts.gpr d _ _ ?_
  intro x l
  refine Accepts.gpr d _ _ ?_
  intro y m
  refine Accepts.read d _ _ (readsCL _) ?_
  intro cnt q
  refine Accepts.guard d _ _ ?_
  exact Accepts.register d _ (Canonical.next (op.low d) (k := 2) (by decide))
    (some (.right cnt)) (dst c rm) op.legacy.operand x y

theorem shldMemImm (d : DecoderState inst i s) (extra : OperandState s)
    (mod : BitVec 2) (reg rm : BitVec 3) (hm : mod ≠ 3) :
    Accepts op k (Instructions.SHLD_MEMv_GPRv_IMMb (BitVec.add ip 2#64) c mod reg rm) := by
  have size : Size c.operand_size := op.legacy.operand
  obtain ⟨r,l,f,ok,run⟩ := d.address op.legacy k (BitVec.add ip 2#64) mod rm 1 hm
  unfold Instructions.SHLD_MEMv_GPRv_IMMb
  cases r with
  | error e =>
    intro form
    refine op.fetchError d l (f e rfl) ?_
    intro z v
    rw [form z v,specM_bind_run_error _ _ (run z v)]
  | ok p =>
    obtain ⟨off,seg,next,rip,rsp⟩ := p
    obtain ⟨which,adv⟩ := ok off seg next rip rsp rfl
    refine Accepts.afterRead _ _ run ?_
    refine Accepts.gpr d _ _ ?_
    intro y m
    refine Accepts.read d _ _ (d.fetch next 8 (.inl rfl)) ?_
    intro cnt q
    refine Accepts.step _ _ (BitVec.add next 1#64) (fun _ => rfl) ?_
    obtain ⟨p,rel⟩ := op.legacy.relative rip off (BitVec.add next 1#64)
    refine Accepts.step _ _ p (fun t => liftM_run_of_ok rel t) ?_
    obtain ⟨a,hs⟩ := extra.segment d op.legacy which p
    refine Accepts.guard d _ _ ?_
    refine Accepts.memory d extra _ (immCanonical (op.low d) adv) (some (.left cnt)) hs size y
      .Memory_Read_Modify_Write false (.inr rfl) (fun _ => rfl) _ ?_
    exact fun _ _ => finishImm _ _ _

theorem shrdMemImm (d : DecoderState inst i s) (extra : OperandState s)
    (mod : BitVec 2) (reg rm : BitVec 3) (hm : mod ≠ 3) :
    Accepts op k (Instructions.SHRD_MEMv_GPRv_IMMb (BitVec.add ip 2#64) c mod reg rm) := by
  have size : Size c.operand_size := op.legacy.operand
  obtain ⟨r,l,f,ok,run⟩ := d.address op.legacy k (BitVec.add ip 2#64) mod rm 1 hm
  unfold Instructions.SHRD_MEMv_GPRv_IMMb
  cases r with
  | error e =>
    intro form
    refine op.fetchError d l (f e rfl) ?_
    intro z v
    rw [form z v,specM_bind_run_error _ _ (run z v)]
  | ok p =>
    obtain ⟨off,seg,next,rip,rsp⟩ := p
    obtain ⟨which,adv⟩ := ok off seg next rip rsp rfl
    refine Accepts.afterRead _ _ run ?_
    refine Accepts.gpr d _ _ ?_
    intro y m
    refine Accepts.read d _ _ (d.fetch next 8 (.inl rfl)) ?_
    intro cnt q
    refine Accepts.step _ _ (BitVec.add next 1#64) (fun _ => rfl) ?_
    obtain ⟨p,rel⟩ := op.legacy.relative rip off (BitVec.add next 1#64)
    refine Accepts.step _ _ p (fun t => liftM_run_of_ok rel t) ?_
    obtain ⟨a,hs⟩ := extra.segment d op.legacy which p
    refine Accepts.guard d _ _ ?_
    refine Accepts.memory d extra _ (immCanonical (op.low d) adv) (some (.right cnt)) hs size y
      .Memory_Read_Modify_Write false (.inr rfl) (fun _ => rfl) _ ?_
    exact fun _ _ => finishImm _ _ _

theorem shldMemCL (d : DecoderState inst i s) (extra : OperandState s)
    (mod : BitVec 2) (reg rm : BitVec 3) (hm : mod ≠ 3) :
    Accepts op k (Instructions.SHLD_MEMv_GPRv_CL (BitVec.add ip 2#64) c mod reg rm) := by
  have size : Size c.operand_size := op.legacy.operand
  obtain ⟨r,l,f,ok,run⟩ := d.address op.legacy k (BitVec.add ip 2#64) mod rm 1 hm
  unfold Instructions.SHLD_MEMv_GPRv_CL
  cases r with
  | error e =>
    intro form
    refine op.fetchError d l (f e rfl) ?_
    intro z v
    rw [form z v,specM_bind_run_error _ _ (run z v)]
  | ok p =>
    obtain ⟨off,seg,next,rip,rsp⟩ := p
    obtain ⟨which,adv⟩ := ok off seg next rip rsp rfl
    have can := Canonical.afterModRM (op.low d) adv
    refine Accepts.afterRead _ _ run ?_
    refine Accepts.gpr d _ _ ?_
    intro y m
    refine Accepts.read d _ _ (readsCL _) ?_
    intro cnt q
    obtain ⟨p,rel⟩ := op.legacy.relative rip off next
    refine Accepts.step _ _ p (fun t => liftM_run_of_ok rel t) ?_
    obtain ⟨a,hs⟩ := extra.segment d op.legacy which p
    refine Accepts.guard d _ _ ?_
    refine Accepts.memory d extra next can (some (.left cnt)) hs size y
      .Memory_Read_Modify_Write false (.inr rfl) (fun _ => rfl) _ ?_
    exact fun _ _ => finishNext _ _ _

theorem shrdMemCL (d : DecoderState inst i s) (extra : OperandState s)
    (mod : BitVec 2) (reg rm : BitVec 3) (hm : mod ≠ 3) :
    Accepts op k (Instructions.SHRD_MEMv_GPRv_CL (BitVec.add ip 2#64) c mod reg rm) := by
  have size : Size c.operand_size := op.legacy.operand
  obtain ⟨r,l,f,ok,run⟩ := d.address op.legacy k (BitVec.add ip 2#64) mod rm 1 hm
  unfold Instructions.SHRD_MEMv_GPRv_CL
  cases r with
  | error e =>
    intro form
    refine op.fetchError d l (f e rfl) ?_
    intro z v
    rw [form z v,specM_bind_run_error _ _ (run z v)]
  | ok p =>
    obtain ⟨off,seg,next,rip,rsp⟩ := p
    obtain ⟨which,adv⟩ := ok off seg next rip rsp rfl
    have can := Canonical.afterModRM (op.low d) adv
    refine Accepts.afterRead _ _ run ?_
    refine Accepts.gpr d _ _ ?_
    intro y m
    refine Accepts.read d _ _ (readsCL _) ?_
    intro cnt q
    obtain ⟨p,rel⟩ := op.legacy.relative rip off next
    refine Accepts.step _ _ p (fun t => liftM_run_of_ok rel t) ?_
    obtain ⟨a,hs⟩ := extra.segment d op.legacy which p
    refine Accepts.guard d _ _ ?_
    refine Accepts.memory d extra next can (some (.right cnt)) hs size y
      .Memory_Read_Modify_Write false (.inr rfl) (fun _ => rfl) _ ?_
    exact fun _ _ => finishNext _ _ _

def byModRM (reg : BitVec 3 → BitVec 3 → Prefix.SM Unit)
    (mem : BitVec 2 → BitVec 3 → BitVec 3 → Prefix.SM Unit) (b : BitVec 8) : Prefix.SM Unit :=
  if b.extractLsb' 6 2 = 3#2 then reg (b.extractLsb' 3 3) (b.extractLsb' 0 3)
  else mem (b.extractLsb' 6 2) (b.extractLsb' 3 3) (b.extractLsb' 0 3)

theorem select (op : Opcode i s true c ip byte n j keep) (d : DecoderState inst i s)
    (body : Prefix.SM Unit) (dispatch : op.RunsForm j body)
    (fail : ∀ (z t : BusCpu) (e : Prefix.Error),
      (Mem_Fetch (BitVec.add ip 1#64) 8).run z = (.error e,t) → body.run z = (.error e,t))
    (reg : BitVec 3 → BitVec 3 → Prefix.SM Unit)
    (mem : BitVec 2 → BitVec 3 → BitVec 3 → Prefix.SM Unit)
    (decode : ∀ (z t : BusCpu) (b : BitVec 8),
      (Mem_Fetch (BitVec.add ip 1#64) 8).run z = (.ok b,t) → In64BitMode t →
      DecoderFeatures t → body.run z = (byModRM reg mem b).run t)
    (regOk : ∀ r m k, Accepts op k (reg r m))
    (memOk : ∀ md r m k, md ≠ 3 → Accepts op k (mem md r m)) : PathReplay i s := by
  rcases op.modRM d _ dispatch fail (byModRM reg mem) decode with done | ⟨b,k,form⟩
  · exact done
  · unfold byModRM at form
    split at form
    · exact regOk _ _ _ form
    · rename_i hm
      exact memOk _ _ _ _ hm form

theorem opA4 (op : Opcode i s true c ip 0xA4 n j keep) (d : DecoderState inst i s)
    (extra : OperandState s) : PathReplay i s := by
  refine select op d (Decode_Legacy_1_Opcode_A4 ip c) (fun z v =>
      decodeLegacy1_run_of_opcodeA4 _ _ _ _ op.legacy.1.1.2.1 (d.mode.after v j) (op.read z v))
    ?_ (Instructions.SHLD_GPRv_GPRv_IMMb (BitVec.add ip 2#64) c)
    (Instructions.SHLD_MEMv_GPRv_IMMb (BitVec.add ip 2#64) c) ?_
    (fun _ _ _ => shldRegImm d _ _) (fun _ _ _ _ hm => shldMemImm d extra _ _ _ hm)
  · intro z u e read
    unfold Decode_Legacy_1_Opcode_A4
    spec_bind_rfl
    exact specM_bind_run_error _ _ read
  · intro z t b read m f
    unfold byModRM
    split
    · rename_i md
      exact decodeLegacy1OpcodeA4_run_of_register z t ip c b md m f read
    · rename_i md
      exact decodeLegacy1OpcodeA4_run_of_memory z t ip c b md m f read

theorem opA5 (op : Opcode i s true c ip 0xA5 n j keep) (d : DecoderState inst i s)
    (extra : OperandState s) : PathReplay i s := by
  refine select op d (Decode_Legacy_1_Opcode_A5 ip c) (fun z v =>
      decodeLegacy1_run_of_opcodeA5 _ _ _ _ op.legacy.1.1.2.1 (d.mode.after v j) (op.read z v))
    ?_ (Instructions.SHLD_GPRv_GPRv_CL (BitVec.add ip 2#64) c)
    (Instructions.SHLD_MEMv_GPRv_CL (BitVec.add ip 2#64) c) ?_
    (fun _ _ _ => shldRegCL d _ _) (fun _ _ _ _ hm => shldMemCL d extra _ _ _ hm)
  · intro z u e read
    unfold Decode_Legacy_1_Opcode_A5
    spec_bind_rfl
    exact specM_bind_run_error _ _ read
  · intro z t b read m f
    unfold byModRM
    split
    · rename_i md
      exact decodeLegacy1OpcodeA5_run_of_register z t ip c b md m f read
    · rename_i md
      exact decodeLegacy1OpcodeA5_run_of_memory z t ip c b md m f read

theorem opAC (op : Opcode i s true c ip 0xAC n j keep) (d : DecoderState inst i s)
    (extra : OperandState s) : PathReplay i s := by
  refine select op d (Decode_Legacy_1_Opcode_AC ip c) (fun z v =>
      decodeLegacy1_run_of_opcodeAC _ _ _ _ op.legacy.1.1.2.1 (d.mode.after v j) (op.read z v))
    ?_ (Instructions.SHRD_GPRv_GPRv_IMMb (BitVec.add ip 2#64) c)
    (Instructions.SHRD_MEMv_GPRv_IMMb (BitVec.add ip 2#64) c) ?_
    (fun _ _ _ => shrdRegImm d _ _) (fun _ _ _ _ hm => shrdMemImm d extra _ _ _ hm)
  · intro z u e read
    unfold Decode_Legacy_1_Opcode_AC
    spec_bind_rfl
    exact specM_bind_run_error _ _ read
  · intro z t b read m f
    unfold byModRM
    split
    · rename_i md
      exact decodeLegacy1OpcodeAC_run_of_register z t ip c b md m f read
    · rename_i md
      exact decodeLegacy1OpcodeAC_run_of_memory z t ip c b md m f read

theorem opAD (op : Opcode i s true c ip 0xAD n j keep) (d : DecoderState inst i s)
    (extra : OperandState s) : PathReplay i s := by
  refine select op d (Decode_Legacy_1_Opcode_AD ip c) (fun z v =>
      decodeLegacy1_run_of_opcodeAD _ _ _ _ op.legacy.1.1.2.1 (d.mode.after v j) (op.read z v))
    ?_ (Instructions.SHRD_GPRv_GPRv_CL (BitVec.add ip 2#64) c)
    (Instructions.SHRD_MEMv_GPRv_CL (BitVec.add ip 2#64) c) ?_
    (fun _ _ _ => shrdRegCL d _ _) (fun _ _ _ _ hm => shrdMemCL d extra _ _ _ hm)
  · intro z u e read
    unfold Decode_Legacy_1_Opcode_AD
    spec_bind_rfl
    exact specM_bind_run_error _ _ read
  · intro z t b read m f
    unfold byModRM
    split
    · rename_i md
      exact decodeLegacy1OpcodeAD_run_of_register z t ip c b md m f read
    · rename_i md
      exact decodeLegacy1OpcodeAD_run_of_memory z t ip c b md m f read

end Kernel.Proofs.Direct.UserInstr.DoubleShift

namespace Kernel.Proofs.Direct.UserInstr
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open scoped X86.Machine.Hardware
set_option autoImplicit false

theorem Opcode.doubleShift [inst : Bindings] {s : BusCpu} {i : Fin 16}
    {c : Instruction_Context} {ip : Addr} {x : BitVec 8} {n j : Nat} {keep : Bool}
    (op : Opcode i s true c ip x n j keep)
    (d : DecoderState inst i s) (extra : OperandState s)
    (hit : x ∈ [0xa4,0xa5,0xac,0xad]) :
    PathReplay i s := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl | rfl | rfl | rfl
  · exact DoubleShift.opA4 op d extra
  · exact DoubleShift.opA5 op d extra
  · exact DoubleShift.opAC op d extra
  · exact DoubleShift.opAD op d extra

end Kernel.Proofs.Direct.UserInstr
