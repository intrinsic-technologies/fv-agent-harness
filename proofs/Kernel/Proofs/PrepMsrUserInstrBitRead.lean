import Kernel.Proofs.PrepMsrUserInstrBitResult
import Kernel.Proofs.UserInstrHint

namespace Kernel.Proofs.Direct.UserInstr.BitForm
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec UserAccess
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000
set_option backward.isDefEq.lazyWhnfCore false
set_option pp.structureInstances false

variable [inst : Bindings] {w : Int} {i : Fin 16} {s : BusCpu} {n j k : Nat}
  {ip : Addr} {c : Instruction_Context} {keep : Bool} {byte : BitVec 8}
  {op : Opcode i s true c ip byte n j keep} {seg : Segment} {off addr : Addr}

def Accepts (op : Opcode i s true c ip byte n j keep) (k : Nat) (body : Prefix.SM Unit) : Prop :=
  op.RunsForm k body → PathReplay i s

theorem Accepts.read {α : Type} (d : DecoderState inst i s)
    (act : Prefix.SM α) (cont : α → Prefix.SM Unit) (h : Prefix.Reads i s k act)
    (rest : ∀ x l, Accepts op l (cont x)) : Accepts op k (act >>= cont) := by
  intro form
  obtain ⟨r,l,f,run⟩ := h
  cases r with
  | error e =>
    refine op.fetchError d l (f e rfl) ?_
    intro z v
    rw [form z v,specM_bind_run_error _ _ (run z v)]
  | ok x =>
    refine rest x l ?_
    intro z v
    rw [form z v,specM_bind_run _ _ (run z v)]

theorem Accepts.step {α : Type} (act : Prefix.SM α) (cont : α → Prefix.SM Unit)
    (x : α) (run : ∀ z : BusCpu, act.run z = (.ok x,z))
    (rest : Accepts op k (cont x)) : Accepts op k (act >>= cont) := by
  intro form
  refine rest ?_
  intro z v
  rw [form z v,specM_bind_run _ _ (run _)]

theorem Accepts.guard (d : DecoderState inst i s) (lock : Bool) (act : Prefix.SM Unit)
    (rest : Accepts op k act) :
    Accepts op k (do
      if lock then
        liftM Report_Invalid_Opcode
      act) := by
  intro form
  cases lock
  · exact rest form
  · refine op.locked d k ?_
    intro z v
    exact form z v

theorem Accepts.register (d : DecoderState inst i s) (a : Addr) (can : Canonical a)
    (kind : Option Edit) (r : BitVec 5) (size : Size w) (x y : Runtime.Bits w) :
    Accepts op k (do
      modify ({ · with Next_IP := a })
      regTail kind r w x y) := by
  intro form
  refine regResult op d k a can kind r size x y ?_
  intro z v
  rw [form z v]
  apply congrArg some
  exact specM_bind_run _ _ (s := afterFetches z k) (t := atNext z k a) (value := ()) rfl

theorem load (h : AccessState inst i s) (hs : SegmentOK seg off addr)
    (size : Size w) (ty : Memory_Access_Type) (lock : Bool)
    (valid : ty = .Memory_Read ∨ ty = .Memory_Read_Modify_Write)
    (rmw : lock = true → ty = .Memory_Read_Modify_Write) (clear : BusLockOff s) :
    (∃ e, DataFault e ∧ ∀ z, Prefix.Variant i s z →
      (Logical_Mem_Read seg off w ty .Normal_Alignment lock).run z =
        (.error e,afterFetches z 1)) ∨
    (∃ x : Runtime.Bits w, ∀ z, Prefix.Variant i s z →
      (Logical_Mem_Read seg off w ty .Normal_Alignment lock).run z =
        (.ok x,dataAccess z "load")) := by
  have width := size.width
  rcases size with rfl|rfl|rfl <;>
    exact UserAccess.read h.hardware h.holes h.backed hs width .Normal_Alignment ty valid
      lock rmw (fun _ => clear)

theorem Accepts.memory (d : DecoderState inst i s) (extra : OperandState s)
    (a : Addr) (can : Canonical a) (kind : Option Edit) (hs : SegmentOK seg off addr)
    (size : Size w) (y : Runtime.Bits w) (ty : Memory_Access_Type) (lock : Bool)
    (valid : ty = .Memory_Read ∨ ty = .Memory_Read_Modify_Write)
    (rmw : lock = true → ty = .Memory_Read_Modify_Write)
    (cont : Runtime.Bits w → Prefix.SM Unit)
    (finish : ∀ x t, (cont x).run t =
      (memTail kind seg off lock w x y).run {t with Next_IP := a}) :
    Accepts op k (Logical_Mem_Read seg off w ty .Normal_Alignment lock >>= cont) := by
  intro form
  have h : AccessState inst i s := ⟨d.hardware,d.memory.holes,d.memory.slots i⟩
  rcases load (h.after k) hs size ty lock valid rmw extra.off with ⟨err,bad,fail⟩|⟨x,run⟩
  · let eff : MemEffect := ⟨(afterFetches (afterFetches s k) 1).oracle,[],[]⟩
    refine (op.memoryFault d (Regs.linear s s.Next_IP s.RFLAGS) (.refl _) eff
      (by intro p hp; cases hp) bad ?_).path
    intro z v
    rw [form z v,specM_bind_run_error _ _ (fail _ (variantAfter v k))]
    obtain ⟨_,_,_,_,rfl⟩ := v
    rfl
  · refine memResult op d k a can kind hs lock size x y ?_
    intro z v
    rw [form z v,specM_bind_run _ _ (run _ (variantAfter v k)),finish]
    rfl

omit inst in
theorem finishNext (a : Addr) (tail : Prefix.SM Unit) (t : BusCpu) :
    (do
      modify ({ · with Next_IP := a })
      tail : Prefix.SM Unit).run t = tail.run {t with Next_IP := a} := rfl

omit inst in
theorem finishImm (a : Addr) (tail : Prefix.SM Unit) (t : BusCpu) :
    (do
      Next_IP.assign (← Std.Bits.Add_int (n := 64) a 1)
      tail : Prefix.SM Unit).run t = tail.run {t with Next_IP := BitVec.add a 1#64} := rfl

end Kernel.Proofs.Direct.UserInstr.BitForm
