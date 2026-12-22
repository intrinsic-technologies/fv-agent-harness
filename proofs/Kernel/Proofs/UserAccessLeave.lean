import Kernel.Proofs.UserAccessPushSized

namespace Kernel.Proofs.Direct.UserAccess
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
set_option backward.isDefEq.lazyWhnfCore false
set_option pp.maxSteps 400

variable {s z : BusCpu} {i : Fin 16} {n : Nat}

theorem writeFrame (s : BusCpu) (v : BitVec n) (size : StackSize n) :
    (Write_RBP (size := n) v).run s = (.ok (),(Operand.reg 5 : Operand n).write s v) := by
  have valid : (n : Int) = 8 ∨ (n : Int) = 16 ∨ (n : Int) = 32 ∨ (n : Int) = 64 := by
    unfold StackSize at size
    omega
  unfold Write_RBP
  simp only [show (0 : Int) ≤ n by omega,decide_true,assert_of_true,pure_bind]
  spec_bind_with (rbp_run s)
  spec_bind_with (liftM_run_of_ok (mergeGPR_run _ valid v _) s)
  simp only [ExceptT.run, ExceptT.mk, monadLift, MonadLift.monadLift,
    ExceptT.lift, Functor.map, RBP_write, gprSet_eq, x86_runtime, modify,
    modifyGet, MonadStateOf.modifyGet]
  rfl

def leaveRegs (s : BusCpu) (v : BitVec n) : Runtime.Array 32 Addr :=
  ((Operand.reg 5 : Operand n).write
    ((Operand.reg 4 : Operand 64).write s
      ((Operand.reg 5 : Operand 64).read s + BitVec.ofNat 64 (n / 8))) v).GPR

private theorem advance (old : Addr) (n : Nat) :
    Std.Bits.Add_int (n := 64) old (↑(n/8 : Nat)) =
      .ok (old + BitVec.ofNat 64 (n/8)) := by
  rw [stdAddInt_eq_ok _ _ (by decide),BitVec.ofInt_natCast]
  rfl

variable [inst : Bindings]

theorem leave (a : AccessState inst i s) (stack : s.SS.is_stack = some true)
    (code : s.SS.is_code.isSome) (data : s.SS.is_64bit_mode_data_segment.isSome)
    (size : StackSize n) :
    (∃ e, DataFault e ∧ ∀ z, UserInstr.Prefix.Variant i s z →
      (Instructions.Operations.LEAVE n).run z = (.error e,afterFetches z 1)) ∨
    (∃ regs, ∀ z, UserInstr.Prefix.Variant i s z →
      (Instructions.Operations.LEAVE n).run z =
        (.ok (),{dataAccess z "load" with GPR := regs})) := by
  rcases pop a.hardware a.holes a.backed stack code data
      ((Operand.reg 5 : Operand 64).read s) size size with ⟨e,f,fail⟩ | ⟨v,rd⟩
  · refine .inl ⟨e,f,?_⟩
    intro z hz
    have bad := fail z hz
    obtain ⟨_,_,_,_,rfl⟩ := hz
    unfold Instructions.Operations.LEAVE
    simp only [size.valid,assert_of_true,pure_bind]
    spec_run_until [MonadState.get => get_run _,RBP => rbp_run _]
    exact specM_bind_run_error _ _ bad
  · refine .inr ⟨leaveRegs s v,?_⟩
    intro z hz
    have ok := rd z hz
    have mode := in64BitMode_of_flatCode64 a.hardware.flat a.hardware.machine.lma
    have sas : (Stack_Address_Size (dataAccess z "load").SS).run (dataAccess z "load") =
        (.ok 64,dataAccess z "load") := by
      obtain ⟨_,_,_,_,rfl⟩ := hz
      exact stackAddressSize_run_of_stack _ _ stack (mode.of_cs_lma_eq rfl rfl)
    obtain ⟨_,_,_,_,rfl⟩ := hz
    unfold Instructions.Operations.LEAVE
    simp only [size.valid,assert_of_true,pure_bind]
    spec_run_until [MonadState.get => get_run _,RBP => rbp_run _,Pop_Stack => ok,
      Stack_Address_Size => sas, Std.Integer.Positive_Divide => divide _ _,
      Std.Bits.Add_int => advance _ n, Write_RSP => writeRSP64_run _ _,
      Write_RBP => writeFrame _ v size]

end Kernel.Proofs.Direct.UserAccess
