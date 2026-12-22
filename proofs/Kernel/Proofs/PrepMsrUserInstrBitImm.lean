import Kernel.Proofs.PrepMsrUserInstrBitIndex

namespace Kernel.Proofs.Direct.UserInstr.BitForm
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec UserAccess
open scoped X86.Machine.Hardware X86.Runtime.Syntax
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000
set_option backward.isDefEq.lazyWhnfCore false
set_option pp.structureInstances false

variable [inst : Bindings] {i : Fin 16} {s : BusCpu} {n j k : Nat}
  {ip : Addr} {c : Instruction_Context} {keep : Bool} {byte : BitVec 8}
  {op : Opcode i s true c ip byte n j keep}

def regImm (kind : Option Edit) (a : Addr) (c : Instruction_Context)
    (rm : BitVec 3) : Prefix.SM Unit := do
  let x ← Read_GPR (dst c rm) c.operand_size
  let y ← Std.Bits.Sign_Extend (source_size := 8) (← Mem_Fetch a 8) c.operand_size
  if c.lock_prefix_present then
    liftM Report_Invalid_Opcode
  Next_IP.assign (← Std.Bits.Add_int (n := 64) a 1)
  regTail kind (dst c rm) c.operand_size x y

def memImm (kind : Option Edit) (lock : Bool) (a : Addr) (c : Instruction_Context)
    (mod : BitVec 2) (rm : BitVec 3) : Prefix.SM Unit := do
  let (off,seg,next,rip,_) ← Effective_Address c.address_size c mod rm 1 a
  let y ← Std.Bits.Sign_Extend (source_size := 8) (← Mem_Fetch next 8) c.operand_size
  let p ← Handle_RIP_Relative_Address c.address_size rip off (← Std.Bits.Add_int (n := 64) next 1)
  match kind with
  | none =>
    if c.lock_prefix_present then
      liftM Report_Invalid_Opcode
    let x ← Logical_Mem_Read seg p c.operand_size .Memory_Read .Normal_Alignment false
    Next_IP.assign (← Std.Bits.Add_int (n := 64) next 1)
    memTail none seg p false c.operand_size x y
  | some e =>
    let x ← Logical_Mem_Read seg p c.operand_size .Memory_Read_Modify_Write .Normal_Alignment lock
    Next_IP.assign (← Std.Bits.Add_int (n := 64) next 1)
    memTail (some e) seg p lock c.operand_size x y

omit inst in
theorem nextImm {next : Addr} (low : ip.toNat < 2^46)
    (adv : Prefix.Advanced (BitVec.add ip 2#64) next) : Canonical (BitVec.add next 1#64) := by
  obtain ⟨k,h,rfl⟩ := adv
  have hc := Canonical.next low (k := 2+k+1) (by omega)
  rw [BitVec.ofNat_add,BitVec.ofNat_add,← BitVec.add_assoc,← BitVec.add_assoc] at hc
  exact hc

omit inst in
theorem nextReg (low : ip.toNat < 2^46) :
    Canonical (BitVec.add (BitVec.add ip 2#64) 1#64) := by
  change Canonical (ip + 2#64 + 1#64)
  rw [BitVec.add_assoc]
  exact Canonical.next low (k := 3) (by decide)

theorem Accepts.signByte (b : BitVec 8) (cont : Runtime.Bits c.operand_size → Prefix.SM Unit)
    (rest : Accepts op k (cont (b.signExtend c.operand_size.toNat))) :
    Accepts op k (Std.Bits.Sign_Extend (source_size := 8) b c.operand_size >>= cont) := by
  have size := op.legacy.operand
  refine Accepts.step _ _ _ ?_ rest
  intro t
  rw [stdSignExtend_eq_pure _ (by decide) (by omega)]
  rfl

theorem Accepts.inc (a : Addr) (cont : Addr → Prefix.SM Unit)
    (rest : Accepts op k (cont (BitVec.add a 1#64))) :
    Accepts op k (liftM (Std.Bits.Add_int (n := 64) a 1) >>= cont) :=
  Accepts.step _ _ (BitVec.add a 1#64) (fun _ => rfl) rest

theorem Accepts.regImm (d : DecoderState inst i s) (kind : Option Edit) (rm : BitVec 3) :
    Accepts op k (BitForm.regImm kind (BitVec.add ip 2#64) c rm) := by
  unfold BitForm.regImm
  refine Accepts.gpr d _ _ ?_
  intro x l
  refine Accepts.read d _ _ (d.bytes.fetch _) ?_
  intro b m
  refine Accepts.signByte b _ ?_
  refine Accepts.guard d _ _ ?_
  refine Accepts.inc _ _ ?_
  exact Accepts.register d _ (nextReg (op.low d)) kind (dst c rm) op.legacy.operand x _

theorem Accepts.memImm (d : DecoderState inst i s) (extra : OperandState s)
    (kind : Option Edit) (lock : Bool) (mod : BitVec 2) (rm : BitVec 3) (hm : mod ≠ 3) :
    Accepts op k (BitForm.memImm kind lock (BitVec.add ip 2#64) c mod rm) := by
  have size : Size c.operand_size := op.legacy.operand
  obtain ⟨r,l,f,ok,run⟩ := d.address op.legacy k (BitVec.add ip 2#64) mod rm 1 hm
  unfold BitForm.memImm
  cases r with
  | error e =>
    intro form
    refine op.fetchError d l (f e rfl) ?_
    intro z v
    rw [form z v,specM_bind_run_error _ _ (run z v)]
  | ok p =>
    obtain ⟨off,seg,next,rip,rsp⟩ := p
    obtain ⟨which,adv⟩ := ok off seg next rip rsp rfl
    have can := nextImm (op.low d) adv
    refine Accepts.afterRead _ _ run ?_
    refine Accepts.read d _ _ (d.bytes.fetch next) ?_
    intro b m
    refine Accepts.signByte b _ ?_
    refine Accepts.inc _ _ ?_
    obtain ⟨p,rel⟩ := op.legacy.relative rip off (BitVec.add next 1#64)
    refine Accepts.step _ _ p (fun t => liftM_run_of_ok rel t) ?_
    obtain ⟨a,hs⟩ := extra.segment d op.legacy which p
    let y := b.signExtend c.operand_size.toNat
    cases kind with
    | none =>
      refine Accepts.guard d _ _ ?_
      refine Accepts.memory d extra _ can none hs size y .Memory_Read false
        (.inl rfl) (by simp) _ ?_
      exact fun _ _ => finishImm next _ _
    | some e =>
      refine Accepts.memory d extra _ can (some e) hs size y .Memory_Read_Modify_Write lock
        (.inr rfl) (fun _ => rfl) _ ?_
      exact fun _ _ => finishImm next _ _

end Kernel.Proofs.Direct.UserInstr.BitForm
