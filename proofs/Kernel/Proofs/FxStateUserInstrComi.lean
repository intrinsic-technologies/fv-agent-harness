import Kernel.Proofs.FxStateUserInstrCompare
import Kernel.Proofs.FxStateUserInstrStatus
import Kernel.Proofs.FxStateUserInstrTop

namespace Kernel.Proofs.Direct.UserInstr.Fx
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 310000
set_option backward.isDefEq.lazyWhnfCore false
set_option pp.structureInstances false

theorem Uniform.flag (j : Nat) (v : BitVec 1) (ok : j ≠ 9 ∧ j ≠ 12 ∧ j ≠ 13 ∧ j ≠ 17) :
    Uniform (_root_.modify fun s => {s with RFLAGS := Runtime.setSlice s.RFLAGS j 1 v}) :=
  Uniform.modify _ (fun _ => ⟨rfl,rfl,SafeFlags.bit _ j v ok,id⟩) (fun _ _ => rfl)

theorem Uniform.fcomi (x y : BitVec 80) (i : BitVec 3) (ordered : Bool) :
    Uniform (Instructions.Operations.FCOMI x y i ordered) := by
  obtain ⟨⟨z,f⟩,cmp⟩ := Arith.compare x y ordered false (fun bad => by contradiction)
  unfold Instructions.Operations.FCOMI FP87_Status.setC1 FP87_Status.setSF
    RFLAGS.setOF RFLAGS.setSF RFLAGS.setAF RFLAGS.setZF RFLAGS.setPF RFLAGS.setCF
  simp only [stdZero_eq_pure (size := 6) (by decide),pure_bind,cmp,liftM_ok]
  refine (Uniform.fswBit 9 0).bind (fun _ => ?_)
  refine (Uniform.empty 0 (by decide)).bind (fun _ => ?_)
  refine (Uniform.empty (Runtime.Unsigned i) (unsigned_range i rfl)).bind (fun _ => ?_)
  repeat' first
  | with_reducible refine Uniform.bind ?_ (fun _ => ?_)
  | with_reducible refine Uniform.ite _ (fun _ => ?_) (fun _ => ?_)
  | with_reducible exact Uniform.pure _
  | with_reducible exact Uniform.fswBit _ _
  | with_reducible exact Uniform.flag _ _ (by decide)
  | with_reducible exact Uniform.im
  | with_reducible exact Uniform.unmasked _
  | with_reducible exact Uniform.process _

variable [inst : Bindings]

def comi (ip : Addr) (c : Instruction_Context) (m : BitVec 2) (r b : BitVec 3)
    (op : BitVec 8) (ordered pop : Bool) : Action Unit := do
  if c.lock_prefix_present then liftM Report_Invalid_Opcode
  if !(← FP87.Is_Enabled) then liftM Report_Not_Available_Exception
  FP87.Check_For_Pending_Unmasked_Floating_Point_Exceptions
  let x ← X86.Helpers.ST 0
  let y ← X86.Helpers.ST (Runtime.Unsigned b)
  modify ({ · with Next_IP := ip })
  let wr ← Instructions.Operations.FCOMI x y (Runtime.sliceInclusive b 2 0) ordered
  if wr then
    if pop then FP87.Pop else pure ()
  record op (modRM m r b)

theorem Sets.comi (env : Walk.PlatformControls inst) (ip : Addr) (c : Instruction_Context)
    (m : BitVec 2) (r b : BitVec 3) (op : BitVec 8) (ordered pop : Bool) :
    Sets ip (Fx.comi ip c m r b op ordered pop) := by
  unfold Fx.comi
  apply Sets.guard c
  refine Uniform.checkPending.thenSets (fun _ => ?_)
  refine (Uniform.st 0 (by decide)).thenSets (fun _ => ?_)
  refine (Uniform.st (Runtime.Unsigned b) (unsigned_range b rfl).2).thenSets (fun _ => ?_)
  refine (Sets.next ip).thenUniform (fun _ => ?_)
  refine (Uniform.fcomi _ _ _ ordered).bind (fun _ => ?_)
  have last := Uniform.record env op (modRM m r b)
  repeat' first
  | with_reducible exact last
  | with_reducible refine Uniform.bind ?_ (fun _ => ?_)
  | with_reducible refine Uniform.ite _ (fun _ => ?_) (fun _ => ?_)
  | with_reducible exact Uniform.pop
  | with_reducible exact Uniform.pure _

end Kernel.Proofs.Direct.UserInstr.Fx
