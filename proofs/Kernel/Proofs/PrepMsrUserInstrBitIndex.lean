import Kernel.Proofs.PrepMsrUserInstrBitRead
import Kernel.Proofs.UserInstrBswap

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

def dst (c : Instruction_Context) (rm : BitVec 3) : BitVec 5 :=
  Runtime.concatBits (leftSize := 2) (rightSize := 3)
    (Runtime.concatBits (leftSize := 1) (rightSize := 1) c.rex_b4 c.rex_b3) rm

def src (c : Instruction_Context) (reg : BitVec 3) : BitVec 5 :=
  Runtime.concatBits (leftSize := 2) (rightSize := 3)
    (Runtime.concatBits (leftSize := 1) (rightSize := 1) c.rex_r4 c.rex_r3) reg

def regIndex (kind : Option Edit) (a : Addr) (c : Instruction_Context)
    (reg rm : BitVec 3) : Prefix.SM Unit := do
  let x ← Read_GPR (dst c rm) c.operand_size
  let y ← Read_GPR (src c reg) c.operand_size
  if c.lock_prefix_present then
    liftM Report_Invalid_Opcode
  modify ({ · with Next_IP := a })
  regTail kind (dst c rm) c.operand_size x y

def memIndex (kind : Option Edit) (lock : Bool) (a : Addr) (c : Instruction_Context)
    (mod : BitVec 2) (reg rm : BitVec 3) : Prefix.SM Unit := do
  let (off,seg,next,rip,_) ← Effective_Address c.address_size c mod rm 1 a
  let y ← Read_GPR (src c reg) c.operand_size
  let delta ← Calculate_Bit_Offset (operand_size := c.operand_size) y
  let p ← Handle_RIP_Relative_Address c.address_size rip (off + delta) next
  match kind with
  | none =>
    if c.lock_prefix_present then
      liftM Report_Invalid_Opcode
    let x ← Logical_Mem_Read seg p c.operand_size .Memory_Read .Normal_Alignment false
    modify ({ · with Next_IP := next })
    memTail none seg p false c.operand_size x y
  | some e =>
    let x ← Logical_Mem_Read seg p c.operand_size .Memory_Read_Modify_Write .Normal_Alignment lock
    modify ({ · with Next_IP := next })
    memTail (some e) seg p lock c.operand_size x y

theorem Accepts.gpr (d : DecoderState inst i s) (r : BitVec 5)
    (cont : Runtime.Bits c.operand_size → Prefix.SM Unit)
    (rest : ∀ x l, Accepts op l (cont x)) :
    Accepts op k (Read_GPR r c.operand_size >>= cont) := by
  have h := op.legacy.operand
  exact Accepts.read d _ _ (.reg d.mode _ _ (by omega) (by omega)) rest

theorem Accepts.afterRead {α : Type} (act : Prefix.SM α) (cont : α → Prefix.SM Unit)
    {x : α} {l : Nat} (run : ∀ z, Prefix.Variant i s z →
      act.run (afterFetches z k) = (.ok x,afterFetches z l))
    (rest : Accepts op l (cont x)) : Accepts op k (act >>= cont) := by
  intro form
  refine rest ?_
  intro z v
  rw [form z v,specM_bind_run _ _ (run z v)]

theorem Accepts.regIndex (d : DecoderState inst i s) (kind : Option Edit) (reg rm : BitVec 3) :
    Accepts op k (BitForm.regIndex kind (BitVec.add ip 2#64) c reg rm) := by
  unfold BitForm.regIndex
  refine Accepts.gpr d _ _ ?_
  intro x l
  refine Accepts.gpr d _ _ ?_
  intro y m
  refine Accepts.guard d _ _ ?_
  exact Accepts.register d (BitVec.add ip 2#64) (Canonical.next (op.low d) (k := 2) (by decide))
    kind (dst c rm) op.legacy.operand x y

theorem Accepts.memIndex (d : DecoderState inst i s) (extra : OperandState s)
    (kind : Option Edit) (lock : Bool) (mod : BitVec 2) (reg rm : BitVec 3) (hm : mod ≠ 3) :
    Accepts op k (BitForm.memIndex kind lock (BitVec.add ip 2#64) c mod reg rm) := by
  have size : Size c.operand_size := op.legacy.operand
  obtain ⟨r,l,f,ok,run⟩ := d.address op.legacy k (BitVec.add ip 2#64) mod rm 1 hm
  unfold BitForm.memIndex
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
    refine Accepts.step _ _ (bitStringOffset y)
      (fun t => liftM_run_of_ok (size.offset y) t) ?_
    obtain ⟨p,rel⟩ := op.legacy.relative rip (off + bitStringOffset y) next
    refine Accepts.step _ _ p (fun t => liftM_run_of_ok rel t) ?_
    obtain ⟨a,hs⟩ := extra.segment d op.legacy which p
    cases kind with
    | none =>
      refine Accepts.guard d _ _ ?_
      refine Accepts.memory d extra next can none hs size y .Memory_Read false
        (.inl rfl) (by simp) _ ?_
      exact fun _ _ => finishNext _ _ _
    | some e =>
      refine Accepts.memory d extra next can (some e) hs size y .Memory_Read_Modify_Write lock
        (.inr rfl) (fun _ => rfl) _ ?_
      exact fun _ _ => finishNext _ _ _

end Kernel.Proofs.Direct.UserInstr.BitForm
