import Kernel.Proofs.UserAccessStackOp
import Kernel.Proofs.UserAccessLeave
import Kernel.Proofs.UserInstrVex

namespace Kernel.Proofs.Direct.UserAccess
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
set_option backward.isDefEq.lazyWhnfCore false
set_option pp.maxSteps 400

structure StackReady (inst : Bindings) (i : Fin 16) (s : BusCpu) : Prop extends AccessState inst i s where
  stack : s.SS.is_stack = some true
  code : s.SS.is_code.isSome
  data : s.SS.is_64bit_mode_data_segment.isSome
  cs : s.CS.selector = 0x2b

def stackOut (s : BusCpu) (regs : Runtime.Array 32 Addr) (o : Runtime.Oracle)
    (events : List String) (ops : Stores) : BusCpu :=
  {s with
    GPR := regs, oracle := o,
    traceEventsRev := events.map (fun k => ("isa.memory",k)) ++ s.traceEventsRev,
    external := storeBytes ops s.external}

def StackRun (i : Fin 16) (s : BusCpu) (act : UserInstr.Prefix.SM Unit) : Prop :=
  ∃ r : Except Fault Unit, ∃ regs o events ops, Confined i ops ∧ (∀ e, r = .error e → DataFault e) ∧
    ∀ z, UserInstr.Prefix.Variant i s z → act.run z = (r,stackOut z regs o events ops)

def StackForm (i : Fin 16) (s : BusCpu) (ip : Addr) (act : UserInstr.Prefix.SM Unit) : Prop :=
  (∀ z, UserInstr.Prefix.Variant i s z → act.run z = (.error UserInstr.Prefix.ud,z)) ∨
  ∃ r : Except Fault Unit, ∃ regs o events ops, Confined i ops ∧ (∀ e, r = .error e → DataFault e) ∧
    ∀ z, UserInstr.Prefix.Variant i s z →
      act.run z = (r,stackOut {z with Next_IP := ip} regs o events ops)

variable {s z : BusCpu} {i : Fin 16} {n : Nat} {c : Instruction_Context}
  {act tail : UserInstr.Prefix.SM Unit} {ip : Addr}

theorem StackForm.ofRun (lock : Bool)
    (form : ∀ z, UserInstr.Prefix.Variant i s z → act.run z =
      if lock then (.error UserInstr.Prefix.ud,z) else tail.run {z with Next_IP := ip})
    (ok : StackRun i {s with Next_IP := ip} tail) : StackForm i s ip act := by
  cases lock
  · obtain ⟨r,regs,o,ev,ops,hc,f,run⟩ := ok
    exact .inr ⟨r,regs,o,ev,ops,hc,f,fun z hz =>
      (form z hz).trans (run _ (variantNext hz ip))⟩
  · exact .inl form

theorem StackRun.failure (e : Fault) (bits : Nat) (err : DataFault e)
    (fail : ∀ z, UserInstr.Prefix.Variant i s z → act.run z = (.error e,skipBits z bits)) :
    StackRun i s act := by
  refine ⟨.error e,s.GPR,oracleSkip s.oracle bits,[],[],by simp [Confined],
    fun _ eq => by cases eq; exact err,?_⟩
  intro z hz
  rw [fail z hz]
  obtain ⟨_,_,_,_,rfl⟩ := hz
  rfl

theorem StackRun.loaded (regs : Runtime.Array 32 Addr)
    (run : ∀ z, UserInstr.Prefix.Variant i s z →
      act.run z = (.ok (),{dataAccess z "load" with GPR := regs})) :
    StackRun i s act := by
  refine ⟨.ok (),regs,oracleSkip s.oracle 464,["load"],[],by simp [Confined],
    fun _ eq => by contradiction,?_⟩
  intro z hz
  rw [run z hz]
  obtain ⟨_,_,_,_,rfl⟩ := hz
  rfl

variable [inst : Bindings]

theorem StackReady.next (h : StackReady inst i s) (ip : Addr) :
    StackReady inst i {s with Next_IP := ip} :=
  ⟨h.toAccessState.next ip,h.stack,h.code,h.data,h.cs⟩

theorem StackReady.after (h : StackReady inst i s) (k : Nat) :
    StackReady inst i (afterFetches s k) :=
  ⟨h.toAccessState.after k,h.stack,h.code,h.data,h.cs⟩

theorem StackReady.mode (h : StackReady inst i s) (hz : UserInstr.Prefix.Variant i s z) :
    In64BitMode z := by
  obtain ⟨_,_,_,_,rfl⟩ := hz
  exact in64BitMode_of_flatCode64 h.hardware.flat h.hardware.machine.lma

theorem StackReady.push (h : StackReady inst i s) (v : BitVec n) (size : StackSize n) :
    StackRun i s (Instructions.Operations.PUSH n v) := by
  rcases pushOp h.toAccessState h.stack h.cs v size with ⟨e,b,err,fail⟩ | ⟨ops,hc,run⟩
  · exact .failure e b err fail
  · refine ⟨.ok (),pushRegs s n,oracleSkip s.oracle 336,["store"],ops,hc,
      fun _ eq => by contradiction,?_⟩
    intro z hz
    rw [run z hz]
    obtain ⟨_,_,_,_,rfl⟩ := hz
    rfl

theorem StackReady.leave (h : StackReady inst i s) (size : StackSize n) :
    StackRun i s (Instructions.Operations.LEAVE n) := by
  rcases UserAccess.leave h.toAccessState h.stack h.code h.data size with
      ⟨e,err,fail⟩ | ⟨regs,run⟩
  · exact .failure e 464 err fail
  · exact .loaded regs run

def popReg (n : Nat) (r : BitVec 5) : UserInstr.Prefix.SM Unit := do
  let (v,rsp) ← Instructions.Operations.POP n
  Write_RSP (size := 64) rsp
  Write_GPR (size := n) r v

def popRegs (s : BusCpu) (r : BitVec 5) (v : BitVec n) : Runtime.Array 32 Addr :=
  ((Operand.reg r : Operand n).write
    ((Operand.reg 4 : Operand 64).write s (stackPtr s + BitVec.ofNat 64 (n/8))) v).GPR

theorem StackReady.popReg (h : StackReady inst i s) (size : StackSize n) (r : BitVec 5) :
    StackRun i s (UserAccess.popReg n r) := by
  rcases popOp h.toAccessState h.stack h.code h.data size with ⟨e,err,fail⟩ | ⟨v,run⟩
  · refine .failure e 464 err ?_
    intro z hz
    exact specM_bind_run_error _ _ (fail z hz)
  · refine .loaded (popRegs s r v) ?_
    intro z hz
    have mode := h.mode hz
    have valid : (n : Int) = 8 ∨ (n : Int) = 16 ∨ (n : Int) = 32 ∨ (n : Int) = 64 := by
      unfold StackSize at size
      omega
    unfold UserAccess.popReg
    spec_bind_with (run z hz)
    spec_bind_with (writeRSP64_run _ _)
    refine (writeGPR_run ((Operand.reg 4 : Operand 64).write (dataAccess z "load")
      (stackPtr s + BitVec.ofNat 64 (n/8))) r n valid v (mode.of_cs_lma_eq rfl rfl)).trans ?_
    obtain ⟨_,_,_,_,rfl⟩ := hz
    rfl

end Kernel.Proofs.Direct.UserAccess
