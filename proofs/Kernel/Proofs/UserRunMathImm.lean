import Kernel.Proofs.UserRunMathPair

namespace Kernel.Proofs.Direct.UserInstr.Multiply
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000
set_option pp.structureInstances false

variable [inst : Bindings] {i : Fin 16} {s z t u : BusCpu} {n j len : Nat} {ip : Addr}
  {c : Instruction_Context} {keep : Bool} {byte : BitVec 8}

def regImm (w : Int) (ip : Addr) (c : Instruction_Context) (reg rm : BitVec 3) :
    Prefix.SM Unit := do
  let x ← Read_GPR (src c rm) c.operand_size
  let y ← Std.Bits.Sign_Extend (source_size := w) (← Mem_Fetch ip w) c.operand_size
  if c.lock_prefix_present then
    liftM Report_Invalid_Opcode
  Next_IP.assign (← Std.Bits.Add_int (n := 64) ip (← Std.Integer.Positive_Divide w 8))
  finish .immediate c.operand_size (dst c reg) x y

def memImm (w : Int) (ip : Addr) (c : Instruction_Context) (md : BitVec 2) (reg rm : BitVec 3) :
    Prefix.SM Unit := do
  let (off,seg,a,rip,_) ← Effective_Address c.address_size c md rm 1 ip
  let y ← Std.Bits.Sign_Extend (source_size := w) (← Mem_Fetch a w) c.operand_size
  let addr ← Handle_RIP_Relative_Address c.address_size rip off
    (← Std.Bits.Add_int (n := 64) a (← Std.Integer.Positive_Divide w 8))
  if c.lock_prefix_present then
    liftM Report_Invalid_Opcode
  let x ← Logical_Mem_Read seg addr c.operand_size .Memory_Read .Normal_Alignment false
  Next_IP.assign (← Std.Bits.Add_int (n := 64) a (← Std.Integer.Positive_Divide w 8))
  finish .immediate c.operand_size (dst c reg) x y

def endIP (a : Addr) (len : Nat) := a + BitVec.ofNat 64 (len/8)

omit inst in
private theorem canonicalEnd (low : ip.toNat < 2^46) {a : Addr}
    (adv : Prefix.Advanced (BitVec.add ip 2#64) a) (len : Nat) (h : len ≤ 32) :
    Canonical (endIP a len) := by
  obtain ⟨k,hk,rfl⟩ := adv
  have can := Canonical.next low (k := 2 + k + len/8) (by omega)
  rw [BitVec.ofNat_add,BitVec.ofNat_add,← BitVec.add_assoc,← BitVec.add_assoc] at can
  exact can

omit inst in
private theorem increment (a : Addr) (len : Nat) :
    Std.Bits.Add_int (n := 64) a (↑(len/8 : Nat)) = .ok (endIP a len) := by
  rw [stdAddInt_eq_ok _ _ (by decide),BitVec.ofInt_natCast]
  rfl

private theorem regImmediate (op : Opcode i s false c ip byte n j keep)
    (d : DecoderState inst i s) (k : Nat) (reg rm : BitVec 3)
    (width : len = 8 ∨ len = 16 ∨ len = 32) (le : (len : Int) ≤ c.operand_size)
    (form : op.RunsForm k (regImm len (BitVec.add ip 2#64) c reg rm)) : PathReplay i s := by
  let a := BitVec.add ip 2#64
  let x := operand s c (src c rm)
  have h := op.legacy.operand
  have first (z : BusCpu) (v : Prefix.Variant i s z) :
      (Read_GPR (src c rm) c.operand_size).run (afterFetches z k) = (.ok x,afterFetches z k) := by
    rw [readGPR_run _ _ _ (by omega) (by omega) (d.mode.after v k),v.gpr]
    rfl
  obtain ⟨out,l,f,rd⟩ := d.fetch (n := k) a len (by omega)
  cases out with
  | error err =>
    refine op.fetchError d l (f err rfl) ?_
    intro z v
    rw [form z v]
    apply congrArg some
    unfold regImm
    spec_bind_with (first z v)
    exact specM_bind_run_error _ _ (rd z v)
  | ok imm =>
    have raw (z : BusCpu) (v : Prefix.Variant i s z) :
        (decoder false ip c).run (afterFetches z n) =
          some (if c.lock_prefix_present then (.error Prefix.ud,afterFetches z l)
            else (finish .immediate c.operand_size (dst c reg) x
              (imm.signExtend c.operand_size.toNat)).run
              {afterFetches z l with Next_IP := endIP a len}) := by
      rw [form z v]
      apply congrArg some
      unfold regImm
      spec_bind_with (first z v)
      spec_bind_with (rd z v)
      rw [stdSignExtend_eq_pure (n := len) _ (by omega) (by omega : (↑(len : Int).toNat : Int) ≤ c.operand_size)]
      simp only [pure_bind]
      cases c.lock_prefix_present
      · simp only [Bool.false_eq_true,↓reduceIte]
        spec_bind_with (UserAccess.divide len _)
        spec_bind_with (liftM_run_of_ok (increment a len) _)
        rfl
      · rfl
    cases lock : c.lock_prefix_present
    · have adv : Prefix.Advanced (BitVec.add ip 2#64) a :=
        ⟨0,by decide,by simp [a]⟩
      refine register op d .immediate (dst c reg) x (imm.signExtend _) _
        (canonicalEnd (op.low d) adv len (by omega)) l ?_
      intro z v
      rw [raw z v,lock]
      rfl
    · refine op.locked d l ?_
      intro z v
      rw [raw z v,lock]
      rfl

private theorem memImmediateRun (reg rm : BitVec 3) (md : BitVec 2)
    (width : len = 8 ∨ len = 16 ∨ len = 32) (le : (len : Int) ≤ c.operand_size)
    {off a addr : Addr} {seg : Segment} {rip rsp : Bool}
    (ea : (Effective_Address c.address_size c md rm 1 ip).run z =
      (.ok (off,seg,a,rip,rsp),t)) (imm : BitVec len)
    (rd : (Mem_Fetch a len).run t = (.ok imm,u))
    (rel : Handle_RIP_Relative_Address c.address_size rip off (endIP a len) = .ok addr) :
    (memImm len ip c md reg rm).run z =
      if c.lock_prefix_present then (.error Prefix.ud,u)
      else (loaded .immediate c.operand_size (dst c reg) (imm.signExtend c.operand_size.toNat)
        seg addr (endIP a len)).run u := by
  unfold memImm
  spec_bind_with ea
  spec_bind_with rd
  rw [stdSignExtend_eq_pure (n := len) _ (by omega) (by omega : (↑(len : Int).toNat : Int) ≤ c.operand_size)]
  simp only [pure_bind]
  spec_bind_with (UserAccess.divide len u)
  spec_bind_with (liftM_run_of_ok (increment a len) u)
  spec_bind_with (liftM_run_of_ok rel u)
  cases c.lock_prefix_present
  · rcases width with rfl | rfl | rfl <;> rfl
  · rfl

private theorem memImmediate (op : Opcode i s false c ip byte n j keep)
    (d : DecoderState inst i s) (extra : OperandState s) (k : Nat) (reg rm : BitVec 3)
    (md : BitVec 2) (hm : md ≠ 3) (width : len = 8 ∨ len = 16 ∨ len = 32)
    (le : (len : Int) ≤ c.operand_size)
    (form : op.RunsForm k (memImm len (BitVec.add ip 2#64) c md reg rm)) : PathReplay i s := by
  obtain ⟨out,l,f,ok,run⟩ := d.address op.legacy k (BitVec.add ip 2#64) md rm 1 hm
  cases out with
  | error e =>
    refine op.fetchError d l (f e rfl) ?_
    intro z v
    rw [form z v]
    unfold memImm
    exact congrArg some (specM_bind_run_error _ _ (run z v))
  | ok p =>
    obtain ⟨off,seg,a,rip,rsp⟩ := p
    obtain ⟨which,adv⟩ := ok off seg a rip rsp rfl
    obtain ⟨result,y,bad,rd⟩ := d.fetch (n := l) a len (by omega)
    cases result with
    | error err =>
      refine op.fetchError d y (bad err rfl) ?_
      intro z v
      rw [form z v]
      apply congrArg some
      unfold memImm
      spec_bind_with (run z v)
      exact specM_bind_run_error _ _ (rd z v)
    | ok imm =>
      obtain ⟨addr,rel⟩ := op.legacy.relative rip off (endIP a len)
      cases lock : c.lock_prefix_present
      · refine memory op d extra .immediate (dst c reg) (imm.signExtend _) seg which addr _
          (canonicalEnd (op.low d) adv len (by omega)) y ?_
        intro z v
        rw [form z v,memImmediateRun reg rm md width le (run z v) imm (rd z v) rel,lock]
        rfl
      · refine op.locked d y ?_
        intro z v
        rw [form z v,memImmediateRun reg rm md width le (run z v) imm (rd z v) rel,lock]
        rfl

def immBody (w : Int) (ip : Addr) (c : Instruction_Context) (b : BitVec 8) : Prefix.SM Unit :=
  if b.extractLsb' 6 2 = 3 then
    regImm w (BitVec.add ip 2#64) c (b.extractLsb' 3 3) (b.extractLsb' 0 3)
  else
    memImm w (BitVec.add ip 2#64) c (b.extractLsb' 6 2) (b.extractLsb' 3 3) (b.extractLsb' 0 3)

theorem immediate (op : Opcode i s false c ip byte n j keep)
    (d : DecoderState inst i s) (extra : OperandState s) (k : Nat) (b : BitVec 8) (w : Int)
    (width : w = 8 ∨ w = 16 ∨ w = 32) (le : w ≤ c.operand_size)
    (form : op.RunsForm k (immBody w ip c b)) : PathReplay i s := by
  obtain ⟨len,rfl⟩ : ∃ len : Nat, w = len := ⟨w.toNat,by omega⟩
  unfold immBody at form
  split at form
  · exact regImmediate op d k _ _ (by omega) le form
  · exact memImmediate op d extra k _ _ _ (by assumption) (by omega) le form

end Kernel.Proofs.Direct.UserInstr.Multiply
