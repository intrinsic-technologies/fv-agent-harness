import Kernel.Proofs.PrepTablesUserInstrDeny

namespace Kernel.Proofs.Direct.UserInstr.TableCase
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec SystemOp
open scoped X86.Machine.Hardware X86.Runtime.Syntax
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000
set_option pp.structureInstances false

variable {s : BusCpu} {i : Fin 16} {c : Instruction_Context} {ip : Addr}
  {m : BitVec 8} {n j k : Nat} {keep : Bool}

theorem swapgsFault (s : BusCpu) (h : Ring s) (c : Instruction_Context) (ip : Addr)
    (flat : FlatCode64 s.CS) (lma : s.IA32_EFER.LMA = 1) :
    (Instructions.SWAPGS ip c).run s = (.error (denial c.lock_prefix_present),s) := by
  have size : Data_Size_Of_Current_Mode.run s = (.ok 64,s) := by
    unfold Data_Size_Of_Current_Mode
    spec_bind_with (get_run s)
    spec_bind_with (flat.is64Bit s lma)
    rfl
  have fred : X86.CR4.FRED.run s = (.ok 0,s) := by
    change (Except.ok (s.CR4.extractLsb' 32 1),s) = _
    rw [h.cr]
    rfl
  unfold Instructions.SWAPGS
  spec_bind_with size
  cases lock : c.lock_prefix_present
  · spec_bind_with h.long
    spec_bind_with fred
    spec_bind_with (get_run s)
    rw [h.user]
    rfl
  · rfl

variable [inst : Bindings]

def tableLoad (idt : Bool) (c : Instruction_Context) (seg : Segment) (a next : Addr) :
    Walk.Action Unit := do
  if c.lock_prefix_present then
    liftM (Report_Invalid_Opcode)
  if ((← get).VMX_Operation_Mode == VMX_Operation_Type.VMX_Non_Root) then
    if ((← VM_Exec_Controls2).Descriptor_Table_Exiting == 1) then
      VM_Exit VMX_EXIT_GDTR_IDTR
  if ((← get).CPL != 0) then
    liftM (Report_General_Protection_Exception (← X86.Helpers.Std.Bits.Zero 32))
  let limit ← Logical_Mem_Read seg a 16 .Memory_Read .Normal_Alignment false
  let base ← Logical_Mem_Read seg (← X86.Helpers.Std.Bits.Add_int (n := 64) a
    (← X86.Helpers.Std.Integer.Positive_Divide 16 8)) 64 .Memory_Read .Normal_Alignment false
  modify ({ · with Next_IP := next })
  if idt then
    Instructions.Operations.LIDT 64 limit base false
  else
    Instructions.Operations.LGDT false 64 limit base

theorem tableDenied (idt : Bool) (c : Instruction_Context) (seg : Segment) (a next : Addr) :
    Denied (tableLoad idt c seg a next) := by
  refine ⟨c.lock_prefix_present,?_⟩
  intro s h
  unfold tableLoad
  cases lock : c.lock_prefix_present
  · spec_bind_with (get_run s)
    rw [h.vm]
    spec_bind_with (get_run s)
    rw [h.user]
    rfl
  · rfl

theorem tableLoadForm (h : TableCase i s .group7 c ip m n j k keep) (d : DecoderState inst i s)
    (idt : Bool) (hm : m.extractLsb' 6 2 ≠ 3#2)
    (hr : m.extractLsb' 3 3 = if idt then 3 else 2) :
    h.Route k (addrForm ip c m (tableLoad idt c)) := by
  intro z v
  rw [h.dispatch d.mode v]
  apply congrArg some
  have pick : Select_Legacy_1_Opcode_01 c true m = .ok (if idt then 4 else 3) := by
    cases idt <;> simp [Select_Legacy_1_Opcode_01,x86_runtime,pure,Except.pure,hm,hr,
      HAnd.hAnd,AndOp.and,strictAnd]
  simp only [TableOp.body]
  unfold Decode_Legacy_1_Opcode_01
  spec_bind_rfl
  spec_bind_with (h.read z v)
  spec_bind_with (d.mode.after v k)
  spec_bind_with (liftM_run_of_ok pick (afterFetches z k))
  cases idt <;> spec_bind_rfl <;> exact specM_bind_pure_unit_run _ (afterFetches z k)

theorem loadTables (h : TableCase i s .group7 c ip m n j k keep) (d : DecoderState inst i s)
    (extra : OperandState s) (idt : Bool) (hm : m.extractLsb' 6 2 ≠ 3#2)
    (hr : m.extractLsb' 3 3 = if idt then 3 else 2) : FullReplay i s := by
  rcases h.address d extra hm _ (h.tableLoadForm d idt hm hr) with done|⟨seg,a,next,_,_,_,_,form⟩
  · exact done
  exact h.deny d rfl form (tableDenied idt c seg a next)

theorem swapgsForm (h : TableCase i s .group7 c ip m n j k keep) (d : DecoderState inst i s)
    (hm : m.extractLsb' 6 2 = 3) (hr : m.extractLsb' 3 3 = 7) (rm : m.extractLsb' 0 3 = 0) :
    h.Route k (Instructions.SWAPGS (BitVec.add ip 2#64) c) := by
  have pick : Select_Legacy_1_Opcode_01 c true m = .ok 7 := by
    simp [Select_Legacy_1_Opcode_01,x86_runtime,pure,Except.pure,hm,hr,rm,HAnd.hAnd,AndOp.and,strictAnd]
  intro z v
  rw [h.dispatch d.mode v]
  apply congrArg some
  simp only [TableOp.body]
  unfold Decode_Legacy_1_Opcode_01
  spec_bind_rfl
  spec_bind_with (h.read z v)
  spec_bind_with (d.mode.after v k)
  spec_bind_with (liftM_run_of_ok pick (afterFetches z k))
  spec_bind_rfl
  exact specM_bind_pure_unit_run _ (afterFetches z k)

theorem swapgs (h : TableCase i s .group7 c ip m n j k keep) (d : DecoderState inst i s)
    (hm : m.extractLsb' 6 2 = 3) (hr : m.extractLsb' 3 3 = 7) (rm : m.extractLsb' 0 3 = 0) :
    FullReplay i s := by
  refine h.op.denied d.ready c.lock_prefix_present k ?_
  intro z v
  have cs : (afterFetches z k).CS = s.CS := congrArg (·.CS) (v.fixed k)
  have hw := d.hardware.machine.transfer (v.fixed k)
  exact (h.swapgsForm d hm hr rm z v).trans
    (congrArg some (swapgsFault _ (controls d v k) c _ (cs ▸ d.ready.ready.flat) hw.lma))

end Kernel.Proofs.Direct.UserInstr.TableCase
