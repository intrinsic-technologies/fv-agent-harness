import Kernel.Proofs.UserInstrNop
import Kernel.Proofs.UserInstrOperandState

namespace Kernel.Proofs.Direct.UserInstr
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open scoped X86.Machine.Hardware X86.Runtime.Syntax
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

inductive Hint where
  | nta | t0 | t1 | t2 | write

variable [inst : Bindings] {i : Fin 16} {s z t : BusCpu} {n j : Nat} {ip : Addr}
  {c : Instruction_Context} {keep : Bool} {x : BitVec 8}

def Hint.action (h : Hint) (seg : Segment) (off : Addr) : Prefix.SM Unit :=
  match h with
  | .nta => Instructions.Operations.PREFETCH seg off 0 false
  | .t0 => Instructions.Operations.PREFETCH seg off 1 false
  | .t1 => Instructions.Operations.PREFETCH seg off 2 false
  | .t2 => Instructions.Operations.PREFETCH seg off 3 false
  | .write => Instructions.Operations.PREFETCHW seg off 0 false

def Hint.body (h : Hint) (ip : Addr) (c : Instruction_Context) (mod : BitVec 2)
    (rm : BitVec 3) : Prefix.SM Unit := do
  let (off,seg,next,rip,_) ← Effective_Address c.address_size c mod rm 1 ip
  let addr ← Handle_RIP_Relative_Address c.address_size rip off next
  if c.lock_prefix_present then
    liftM (Report_Invalid_Opcode)
  modify ({ · with Next_IP := next })
  h.action seg addr

theorem Hint.ignore (h : Hint) (d : DecoderState inst i s) (t : BusCpu)
    (cs : FlatCode64 t.CS) (lma : t.IA32_EFER.LMA = 1)
    {seg : Segment} {off a : Addr} (access : SegAccess seg off a) :
    (h.action seg off).run t = (.ok (),t) := by
  obtain ⟨e,b,_,rfl⟩ := d.platform
  cases h
  all_goals
    simp only [action]
    first | unfold Instructions.Operations.PREFETCH | unfold Instructions.Operations.PREFETCHW
    spec_bind_rfl
    spec_bind_rfl
    spec_bind_with (access.linear t t.CS cs lma)
    rfl

omit inst in
theorem Prefix.Legacy.relative (legacy : Prefix.Legacy s c) (rip : Bool) (off next : Addr) :
    ∃ a, Handle_RIP_Relative_Address c.address_size rip off next = .ok a := by
  rcases legacy.address with w | w
  · rw [w]
    exact ⟨_,handleRIPRelativeAddress32_run rip off next⟩
  · rw [w]
    exact ⟨_,handleRIPRelativeAddress64_run rip off next⟩

private theorem hintAfter (h : Hint) (d : DecoderState inst i s)
    (cs : FlatCode64 t.CS) (lma : t.IA32_EFER.LMA = 1)
    (mod : BitVec 2) (rm : BitVec 3) (off : Addr) (seg : Segment) (next : Addr)
    (rip rsp : Bool) (addr a : Addr) (access : SegAccess seg addr a)
    (rel : Handle_RIP_Relative_Address c.address_size rip off next = .ok addr)
    (ea : (Effective_Address c.address_size c mod rm 1 ip).run z =
      (.ok (off,seg,next,rip,rsp),t)) :
    (h.body ip c mod rm).run z = (Instructions.NOP_90 next c).run t := by
  unfold Hint.body
  spec_bind_with ea
  spec_bind_with (liftM_run_of_ok rel t)
  unfold Instructions.NOP_90
  cases c.lock_prefix_present
  · simp only [Bool.false_eq_true,↓reduceIte]
    spec_bind_rfl
    exact h.ignore d {t with Next_IP := next} cs lma access
  · rfl

theorem Opcode.prefetchMemory (op : Opcode i s true c ip x n j keep)
    (d : DecoderState inst i s) (extra : OperandState s) (k : Nat)
    (h : Hint) (mod : BitVec 2) (rm : BitVec 3) (hm : mod ≠ 3)
    (form : op.RunsForm k (h.body (BitVec.add ip 2#64) c mod rm)) : PathReplay i s := by
  obtain ⟨r,l,f,ok,run⟩ := d.address op.legacy k (BitVec.add ip 2#64) mod rm 1 hm
  cases r with
  | error e =>
    refine op.fetchError d l (f e rfl) ?_
    intro z v
    rw [form z v]
    unfold Hint.body
    exact congrArg some (specM_bind_run_error _ _ (run z v))
  | ok p =>
    obtain ⟨off,seg,next,rip,rsp⟩ := p
    obtain ⟨which,adv⟩ := ok off seg next rip rsp rfl
    obtain ⟨addr,rel⟩ := op.legacy.relative rip off next
    obtain ⟨a,access⟩ := extra.segment d op.legacy which addr
    refine op.nopAt d l next (.afterModRM (op.low d) adv) ?_
    intro z v
    rw [form z v]
    have ea := run z v
    obtain ⟨st,m,es,_,rfl⟩ := v
    exact congrArg some (hintAfter h d (t := afterFetches (perturb s st m es) l) d.hardware.flat d.mode.lma
      mod rm off seg next rip rsp addr a access.toSegAccess rel ea)

end Kernel.Proofs.Direct.UserInstr
