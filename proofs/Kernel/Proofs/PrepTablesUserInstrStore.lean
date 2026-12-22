import Kernel.Proofs.PrepTablesUserInstrPair
import Kernel.Proofs.PrepTablesUserInstrWord

namespace Kernel.Proofs.Direct.UserInstr.TableCase
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open scoped X86.Machine.Hardware X86.Runtime.Syntax
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000
set_option pp.structureInstances false

variable {i : Fin 16} {s z : BusCpu} {c : Instruction_Context} {ip : Addr}
  {m : BitVec 8} {n j k : Nat} {keep : Bool}

def tableValue (idt : Bool) (s : BusCpu) : BitVec 16 × Addr :=
  if idt then (s.IDTR.limit,s.IDTR.base) else (s.GDTR.limit,s.GDTR.base)

def tableRead (idt : Bool) : Walk.Action (BitVec 16 × Addr) :=
  if idt then Instructions.Operations.SIDT 64 else Instructions.Operations.SGDT 64

theorem tableRead_run (idt : Bool) (s : BusCpu) : (tableRead idt).run s = (.ok (tableValue idt s),s) := by
  cases idt
  · exact congrArg (fun b : Addr => (Except.ok (s.GDTR.limit,b),s))
      (show (s.GDTR.base : BitVec 64).extractLsb' 0 64 = s.GDTR.base from
        BitVec.extractLsb'_eq_self)
  · exact congrArg (fun b : Addr => (Except.ok (s.IDTR.limit,b),s))
      (show (s.IDTR.base : BitVec 64).extractLsb' 0 64 = s.IDTR.base from
        BitVec.extractLsb'_eq_self)

theorem tableValue_eq (idt : Bool) (v : Prefix.Variant i s z) (l : Nat) :
    tableValue idt (afterFetches z l) = tableValue idt s := by
  obtain ⟨_,_,_,_,rfl⟩ := v
  cases idt <;> rfl

variable [inst : Bindings]

def tableStore (idt : Bool) (c : Instruction_Context) (seg : Segment) (a next : Addr) :
    Walk.Action Unit := do
  if c.lock_prefix_present then
    liftM (Report_Invalid_Opcode)
  if ((← get).VMX_Operation_Mode == VMX_Operation_Type.VMX_Non_Root) then
    if ((← VM_Exec_Controls2).Descriptor_Table_Exiting == 1) then
      VM_Exit VMX_EXIT_GDTR_IDTR
  if ((← CR4.UMIP) == 1 and (← get).CPL != 0) then
    liftM (Report_General_Protection_Exception (← X86.Helpers.Std.Bits.Zero 32))
  modify ({ · with Next_IP := next })
  let (limit,base) ← tableRead idt
  Logical_Mem_Write (size := 16) seg a limit .Normal_Alignment false false .Memory_Type_Unknown false
  Logical_Mem_Write (size := 64) seg (← X86.Helpers.Std.Bits.Add_int (n := 64) a
    (← X86.Helpers.Std.Integer.Positive_Divide 16 8)) base .Normal_Alignment false false
      .Memory_Type_Unknown false

theorem tableWrites (seg : Segment) (a : Addr) (limit : BitVec 16) (base : Addr)
    (s : BusCpu) :
    (do
      Logical_Mem_Write (size := 16) seg a limit .Normal_Alignment false false .Memory_Type_Unknown false
      Logical_Mem_Write (size := 64) seg (← X86.Helpers.Std.Bits.Add_int (n := 64) a
        (← X86.Helpers.Std.Integer.Positive_Divide 16 8)) base .Normal_Alignment false false
          .Memory_Type_Unknown false : Walk.Action Unit).run s = (writePair seg a limit base).run s := by
  obtain ⟨result,t,first⟩ : ∃ result t,
      (Logical_Mem_Write (size := 16) seg a limit .Normal_Alignment false false
        .Memory_Type_Unknown false).run s = (result,t) := ⟨_,_,rfl⟩
  unfold writePair
  cases result with
  | error e =>
    refine (specM_bind_run_error _ _ first).trans ?_
    exact (specM_bind_run_error _ _ first).symm
  | ok v =>
    refine (specM_bind_run _ _ first).trans ?_
    symm
    refine (specM_bind_run _ _ first).trans ?_
    symm
    spec_bind_rfl
    spec_bind_rfl
    rfl

theorem tableStore_run (idt : Bool) (h : SystemOp.Ring s) (seg : Segment) (a next : Addr)
    (lock : c.lock_prefix_present = false) :
    (tableStore idt c seg a next).run s =
      (writePair seg a (tableValue idt s).1 (tableValue idt s).2).run {s with Next_IP := next} := by
  have read : (tableRead idt).run {s with Next_IP := next} =
      (.ok ((tableValue idt s).1,(tableValue idt s).2),{s with Next_IP := next}) := by
    rw [tableRead_run]
    cases idt <;> rfl
  unfold tableStore
  rw [lock]
  spec_bind_with (get_run s)
  conv => lhs; rw [h.vm]
  spec_bind_with (cr4UMIP_run s)
  spec_bind_with (get_run s)
  conv => lhs; rw [umip h,h.user]
  spec_bind_rfl
  spec_bind_with read
  cases tableValue idt s with
  | mk limit base => exact tableWrites seg a limit base {s with Next_IP := next}

theorem tableStoreForm (h : TableCase i s .group7 c ip m n j k keep) (d : DecoderState inst i s)
    (idt : Bool) (hm : m.extractLsb' 6 2 ≠ 3#2) (hr : m.extractLsb' 3 3 = if idt then 1 else 0) :
    h.Route k (addrForm ip c m (tableStore idt c)) := by
  have pick : Select_Legacy_1_Opcode_01 c true m = .ok (if idt then 6 else 5) := by
    cases idt <;> simp [Select_Legacy_1_Opcode_01,x86_runtime,pure,Except.pure,hm,hr,
      HAnd.hAnd,AndOp.and,strictAnd]
  intro z v
  rw [h.dispatch d.mode v]
  apply congrArg some
  simp only [TableOp.body]
  unfold Decode_Legacy_1_Opcode_01
  spec_bind_rfl
  spec_bind_with (h.read z v)
  spec_bind_with (d.mode.after v k)
  spec_bind_with (liftM_run_of_ok pick (afterFetches z k))
  cases idt <;> spec_bind_rfl <;> exact specM_bind_pure_unit_run _ (afterFetches z k)

theorem storeTables (h : TableCase i s .group7 c ip m n j k keep) (d : DecoderState inst i s)
    (extra : OperandState s) (idt : Bool) (hm : m.extractLsb' 6 2 ≠ 3#2)
    (hr : m.extractLsb' 3 3 = if idt then 1 else 0) : FullReplay i s := by
  rcases h.addressPair d extra hm _ (h.tableStoreForm d idt hm hr) with
      done|⟨seg,a,next,_,_,l,canon,first,second,form⟩
  · exact done
  cases lock : c.lock_prefix_present with
  | true =>
    refine h.invalid d l ?_
    intro z v
    rw [form z v,tableStore,lock]
    rfl
  | false =>
    refine h.storePair d first second l canon (tableValue idt s).1 (tableValue idt s).2 ?_
    intro z v
    change (decoder TableOp.group7.escape ip c).run _ = _
    rw [form z v,tableStore_run idt (controls d v l) seg a next lock,tableValue_eq idt v l]

end Kernel.Proofs.Direct.UserInstr.TableCase
