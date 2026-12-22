import Kernel.Proofs.PrepTablesUserInstrWordForms
import Kernel.Proofs.PrepMsrUserInstrMov

namespace Kernel.Proofs.Direct.UserInstr.TableCase
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec SystemOp
open scoped X86.Machine.Hardware X86.Runtime.Syntax

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000
set_option pp.structureInstances false

variable {s : BusCpu} {i : Fin 16} {c : Instruction_Context} {ip : Addr}
  {m : BitVec 8} {n j k l : Nat} {keep : Bool} {g : TableOp}

theorem deny [inst : Bindings] (h : TableCase i s g c ip m n j k keep)
    (d : DecoderState inst i s) (esc : g.escape = true) {a : Walk.Action Unit}
    (form : h.Route l a) (failure : Denied a) : FullReplay i s := by
  obtain ⟨bad,run⟩ := failure
  have op := h.op
  rw [esc] at op
  refine op.denied d.ready bad l ?_
  intro z v
  rw [← esc,form z v,run _ (controls d v l)]

inductive Load16
  | lldt | ltr | lmsw

namespace Load16

def group : Load16 → TableOp
  | .lldt | .ltr => .group6
  | .lmsw => .group7

def index : Load16 → BitVec 3
  | .lldt => 2
  | .ltr => 3
  | .lmsw => 6

theorem escaped (op : Load16) : op.group.escape = true := by cases op <;> rfl

def check (op : Load16) (c : Instruction_Context) (body : Walk.Action Unit) :
    Walk.Action Unit :=
  match op with
  | .lldt => do
    if c.lock_prefix_present then
      liftM (Report_Invalid_Opcode)
    if ((← Current_Mode) == Execution_Mode.Real_Address_Mode) then
      liftM (Report_Invalid_Opcode)
    if ((← Current_Mode) == Execution_Mode.Virtual_8086_Mode) then
      liftM (Report_Invalid_Opcode)
    if ((← get).VMX_Operation_Mode == VMX_Operation_Type.VMX_Non_Root) then
      if ((← VM_Exec_Controls2).Descriptor_Table_Exiting == 1) then
        VM_Exit VMX_EXIT_LDTR_TR
    if ((← get).CPL != 0) then
      liftM (Report_General_Protection_Exception (← X86.Helpers.Std.Bits.Zero 32))
    body
  | .ltr => do
    Check_LTR c
    body
  | .lmsw => do
    if c.lock_prefix_present then
      liftM (Report_Invalid_Opcode)
    if ((← Current_Mode) == Execution_Mode.Virtual_8086_Mode) then
      liftM (Report_General_Protection_Exception (← X86.Helpers.Std.Bits.Zero 32))
    if ((← get).CPL != 0) then
      liftM (Report_General_Protection_Exception (← X86.Helpers.Std.Bits.Zero 32))
    body

theorem taskDenied (h : Ring s) (lock : c.lock_prefix_present = false) :
    (Check_LTR c).run s = (.error gp0,s) := by
  unfold Check_LTR
  simp only [lock,Bool.false_eq_true,↓reduceIte]
  spec_bind_with (real h)
  spec_bind_with (get_run s)
  rw [h.vm]
  spec_bind_with (get_run s)
  rw [h.user]
  rfl

theorem fault (op : Load16) (h : Ring s) (c : Instruction_Context) (body : Walk.Action Unit) :
    (op.check c body).run s = (.error (denial c.lock_prefix_present),s) := by
  cases lock : c.lock_prefix_present with
  | true => cases op <;> simp only [check,Check_LTR,lock,↓reduceIte] <;> rfl
  | false =>
    cases op <;> simp only [check,lock,Bool.false_eq_true,↓reduceIte]
    · spec_bind_with h.mode
      spec_bind_with h.mode
      spec_bind_with (get_run s)
      rw [h.vm]
      spec_bind_with (get_run s)
      rw [h.user]
      rfl
    · exact specM_bind_run_error _ _ (taskDenied h lock)
    · spec_bind_with h.mode
      spec_bind_with (get_run s)
      rw [h.user]
      rfl

variable [inst : Bindings]

def effect (op : Load16) (next : Addr) (v : BitVec 16) : Walk.Action Unit := do
  modify ({ · with Next_IP := next })
  match op with
  | .lldt => Instructions.Operations.LLDT v
  | .ltr => Instructions.Operations.LTR v
  | .lmsw => Instructions.Operations.LMSW v

def regForm (op : Load16) (ip : Addr) (c : Instruction_Context) (m : BitVec 8) :
    Walk.Action Unit := do
  let v ← Read_GPR (rmReg c m) 16
  op.check c (op.effect (BitVec.add ip 2#64) v)

def memForm (op : Load16) (c : Instruction_Context) (seg : Segment) (a next : Addr) :
    Walk.Action Unit :=
  op.check c (Logical_Mem_Read seg a 16 .Memory_Read .Normal_Alignment false >>= op.effect next)

theorem regDenied (op : Load16) (ip : Addr) (c : Instruction_Context) (m : BitVec 8) :
    Denied (op.regForm ip c m) := by
  refine ⟨c.lock_prefix_present,?_⟩
  intro s h
  unfold regForm
  spec_bind_with (readGPR16_run s (rmReg c m) h.long)
  exact op.fault h c _

theorem memDenied (op : Load16) (c : Instruction_Context) (seg : Segment) (a next : Addr) :
    Denied (op.memForm c seg a next) :=
  ⟨c.lock_prefix_present,fun _ h => op.fault h c _⟩

end Load16
end Kernel.Proofs.Direct.UserInstr.TableCase
