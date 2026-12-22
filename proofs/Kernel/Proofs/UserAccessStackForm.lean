import Kernel.Proofs.UserAccessStackRun

namespace Kernel.Proofs.Direct.UserAccess
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open scoped X86.Machine.Hardware X86.Runtime.Syntax
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
set_option backward.isDefEq.lazyWhnfCore false
set_option pp.maxSteps 400

def stackWidth (c : Instruction_Context) : Int :=
  if !c.is_mode64 then c.operand_size else if c.rex_w == 1 then 64
    else if c.osz_prefix_present then 16 else 64

def stackReg (c : Instruction_Context) (rm : BitVec 3) : BitVec 5 :=
  Runtime.concatBits (leftSize := 2) (rightSize := 3)
    (Runtime.concatBits (leftSize := 1) (rightSize := 1) c.rex_b4 c.rex_b3) rm

variable {s : BusCpu} {i : Fin 16} {c : Instruction_Context}

theorem stackWidth_cases (mode : c.is_mode64 = true) :
    stackWidth c = 16 ∨ stackWidth c = 64 := by
  simp only [stackWidth,mode,Bool.not_true,Bool.false_eq_true,↓reduceIte]
  split
  · exact .inr rfl
  · split
    · exact .inl rfl
    · exact .inr rfl

theorem stackSize (mode : c.is_mode64 = true) :
    ∃ n : Nat, StackSize n ∧ stackWidth c = n := by
  rcases stackWidth_cases mode with h|h
  · exact ⟨16,.inl rfl,h⟩
  · exact ⟨64,.inr (.inr rfl),h⟩

variable [inst : Bindings]

theorem leaveForm (h : StackReady inst i s) (mode : c.is_mode64 = true) (ip : Addr) :
    StackForm i s ip (Instructions.LEAVE ip c) := by
  obtain ⟨n,size,eq⟩ := stackSize mode
  refine StackForm.ofRun c.lock_prefix_present ?_ ((h.next ip).leave size)
  intro z _
  unfold Instructions.LEAVE
  unfold stackWidth at eq
  simp only [eq]
  cases c.lock_prefix_present <;> rfl

private def pushRegBody (ip : Addr) (c : Instruction_Context) (x : BitVec 8)
    (width : Int) : UserInstr.Prefix.SM Unit := do
  let src ← Read_GPR (stackReg c x[2:0]) width
  if c.lock_prefix_present then
    liftM Report_Invalid_Opcode
  modify ({ · with Next_IP := ip })
  Instructions.Operations.PUSH width src

private def popRmBody (ip : Addr) (c : Instruction_Context) (rm : BitVec 3)
    (width : Int) : UserInstr.Prefix.SM Unit := do
  if c.lock_prefix_present then
    liftM Report_Invalid_Opcode
  modify ({ · with Next_IP := ip })
  let (v,newRsp) ← Instructions.Operations.POP width
  Write_RSP (size := 64) newRsp
  Write_GPR (size := width) (stackReg c rm) v

theorem pushRegForm (h : StackReady inst i s) (mode : c.is_mode64 = true)
    (ip : Addr) (x : BitVec 8) :
    StackForm i s ip (Instructions.PUSH_GPRv_50_0 ip c x) := by
  obtain ⟨n,size,eq⟩ := stackSize mode
  let r := stackReg c x[2:0]
  let v := s.GPR[gprIndex r].setWidth n
  refine StackForm.ofRun c.lock_prefix_present ?_ ((h.next ip).push v size)
  intro z hz
  have rd := readGPR_run z r n (by omega) (by unfold StackSize at size; omega) (h.mode hz)
  change (pushRegBody ip c x (stackWidth c)).run z = _
  rw [eq]
  unfold pushRegBody
  spec_bind_with rd
  obtain ⟨_,_,_,_,rfl⟩ := hz
  cases c.lock_prefix_present <;> rfl

theorem popRmForm (h : StackReady inst i s) (mode : c.is_mode64 = true)
    (ip : Addr) (rm : BitVec 3) :
    StackForm i s ip (Instructions.POP_GPRv_8F ip c rm) := by
  obtain ⟨n,size,eq⟩ := stackSize mode
  refine StackForm.ofRun c.lock_prefix_present ?_ ((h.next ip).popReg size (stackReg c rm))
  intro z _
  change (popRmBody ip c rm (stackWidth c)).run z = _
  rw [eq]
  unfold popRmBody
  cases c.lock_prefix_present <;> rfl

theorem popRegForm (h : StackReady inst i s) (mode : c.is_mode64 = true)
    (ip : Addr) (x : BitVec 8) :
    StackForm i s ip (Instructions.POP_GPRv_58_0 ip c x) :=
  popRmForm h mode ip x[2:0]

end Kernel.Proofs.Direct.UserAccess
