import Kernel.Proofs.FxStateUserInstrComi

namespace Kernel.Proofs.Direct.UserInstr.Fx
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxHeartbeats 250000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore false

theorem Uniform.fcom (x y : BitVec 80) (i : BitVec 3) (ordered : Bool) :
    Uniform (Instructions.Operations.FCOM x y i ordered) := by
  obtain ⟨⟨z,f⟩,cmp⟩ := Arith.compare x y ordered false (fun bad => by contradiction)
  unfold Instructions.Operations.FCOM FP87_Status.setC1 FP87_Status.setSF
    FP87_Status.setC0 FP87_Status.setC2 FP87_Status.setC3
  simp only [stdZero_eq_pure (size := 6) (by decide),pure_bind,cmp,liftM_ok]
  refine (Uniform.empty 0 (by decide)).bind (fun _ => ?_)
  refine (Uniform.empty (Runtime.Unsigned i) (unsigned_range i rfl)).bind (fun _ => ?_)
  repeat' first
  | with_reducible refine Uniform.bind ?_ (fun _ => ?_)
  | with_reducible refine Uniform.ite _ (fun _ => ?_) (fun _ => ?_)
  | with_reducible exact Uniform.pure _
  | with_reducible exact Uniform.fswBit _ _
  | with_reducible exact Uniform.unmasked _
  | with_reducible exact Uniform.process _

theorem Uniform.fcomConvert (x y : BitVec 80) (den : Bool)
    (ok : den = true → Arith.finite (fp87Class y)) :
    Uniform (Instructions.Operations.FCOM_Convert x y den) := by
  obtain ⟨⟨z,f⟩,cmp⟩ := Arith.compare x y true den ok
  unfold Instructions.Operations.FCOM_Convert FP87_Status.setC1 FP87_Status.setSF
    FP87_Status.setC0 FP87_Status.setC2 FP87_Status.setC3
  simp only [stdZero_eq_pure (size := 6) (by decide),pure_bind,cmp,liftM_ok]
  refine (Uniform.empty 0 (by decide)).bind (fun _ => ?_)
  repeat' first
  | with_reducible refine Uniform.bind ?_ (fun _ => ?_)
  | with_reducible refine Uniform.ite _ (fun _ => ?_) (fun _ => ?_)
  | with_reducible exact Uniform.pure _
  | with_reducible exact Uniform.fswBit _ _
  | with_reducible exact Uniform.unmasked _
  | with_reducible exact Uniform.process _

variable [inst : Bindings]

def com (ip : Addr) (c : Instruction_Context) (m : BitVec 2) (r b : BitVec 3)
    (op : BitVec 8) (ordered : Bool) (pops : Nat) : Action Unit := do
  if c.lock_prefix_present then liftM Report_Invalid_Opcode
  if !(← FP87.Is_Enabled) then liftM Report_Not_Available_Exception
  FP87.Check_For_Pending_Unmasked_Floating_Point_Exceptions
  let x ← X86.Helpers.ST 0
  let y ← X86.Helpers.ST (if pops = 2 then 1 else Runtime.Unsigned b)
  modify ({ · with Next_IP := ip })
  let wr ← Instructions.Operations.FCOM x y (Runtime.sliceInclusive b 2 0) ordered
  if wr then
    if pops = 2 then
      FP87.Pop
      FP87.Pop
    else if pops = 1 then FP87.Pop else pure ()
  record op (modRM m r b)

theorem Sets.com (env : Walk.PlatformControls inst) (ip : Addr) (c : Instruction_Context)
    (m : BitVec 2) (r b : BitVec 3) (op : BitVec 8) (ordered : Bool) (pops : Nat) :
    Sets ip (Fx.com ip c m r b op ordered pops) := by
  have lt : (if pops = 2 then 1 else Runtime.Unsigned b) < 8 := by
    split
    · decide
    · exact (unsigned_range b rfl).2
  unfold Fx.com
  apply Sets.guard c
  refine Uniform.checkPending.thenSets (fun _ => ?_)
  refine (Uniform.st 0 (by decide)).thenSets (fun _ => ?_)
  refine (Uniform.st _ lt).thenSets (fun _ => ?_)
  refine (Sets.next ip).thenUniform (fun _ => ?_)
  refine (Uniform.fcom _ _ _ ordered).bind (fun _ => ?_)
  have last := Uniform.record env op (modRM m r b)
  repeat' first
  | with_reducible exact last
  | with_reducible refine Uniform.bind ?_ (fun _ => ?_)
  | with_reducible refine Uniform.ite _ (fun _ => ?_) (fun _ => ?_)
  | with_reducible exact Uniform.pop
  | with_reducible exact Uniform.pure _

end Kernel.Proofs.Direct.UserInstr.Fx
