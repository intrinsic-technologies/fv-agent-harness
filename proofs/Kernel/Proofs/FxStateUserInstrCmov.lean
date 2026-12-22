import Kernel.Proofs.FxStateUserInstrStatus
import Kernel.Proofs.FxStateUserInstrTop

namespace Kernel.Proofs.Direct.UserInstr.Fx
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
set_option backward.isDefEq.lazyWhnfCore false
set_option pp.structureInstances false

theorem Uniform.fcmov (cc : BitVec 4) (v : BitVec 80) (i : BitVec 3) :
    Uniform (Instructions.Operations.FCMOV cc v i) := by
  unfold Instructions.Operations.FCMOV FP87_Status.setIE FP87_Status.setSF FP87_Status.setC1
    FP87_Status.setC0 FP87_Status.setC2 FP87_Status.setC3
  refine (Uniform.cond cc).bind (fun _ => ?_)
  refine (Uniform.empty 0 (by decide)).bind (fun _ => ?_)
  refine (Uniform.empty (Runtime.Unsigned i) (unsigned_range i rfl)).bind (fun _ => ?_)
  repeat' first
  | with_reducible refine Uniform.bind ?_ (fun _ => ?_)
  | with_reducible refine Uniform.ite _ (fun _ => ?_) (fun _ => ?_)
  | with_reducible exact Uniform.pure _
  | with_reducible exact Uniform.fswBit _ _
  | with_reducible exact Uniform.indefinite
  | with_reducible exact Uniform.im
  | with_reducible exact Uniform.flags
  | with_reducible exact Uniform.process _
  | with_reducible exact Uniform.unspecified 1 (by decide)

variable [inst : Bindings]

def move (ip : Addr) (c : Instruction_Context) (m : BitVec 2) (r b : BitVec 3)
    (op : BitVec 8) (cc : BitVec 4) : Action Unit := do
  if c.lock_prefix_present then liftM Report_Invalid_Opcode
  if !(← FP87.Is_Enabled) then liftM Report_Not_Available_Exception
  FP87.Check_For_Pending_Unmasked_Floating_Point_Exceptions
  let src ← X86.Helpers.ST (Runtime.Unsigned b)
  modify ({ · with Next_IP := ip })
  let (result,write) ← Instructions.Operations.FCMOV cc src (Runtime.sliceInclusive b 2 0)
  if write then ST_write 0 result
  record op (modRM m r b)

theorem Sets.move (env : Walk.PlatformControls inst) (ip : Addr) (c : Instruction_Context)
    (m : BitVec 2) (r b : BitVec 3) (op : BitVec 8) (cc : BitVec 4) :
    Sets ip (Fx.move ip c m r b op cc) := by
  unfold Fx.move
  apply Sets.guard c
  refine Uniform.checkPending.thenSets (fun _ => ?_)
  refine (Uniform.st (Runtime.Unsigned b) (unsigned_range b rfl).2).thenSets (fun _ => ?_)
  refine (Sets.next ip).thenUniform (fun _ => ?_)
  refine (Uniform.fcmov cc _ _).bind ?_
  rintro ⟨v,wr⟩
  have record := Uniform.record env op (modRM m r b)
  refine Uniform.ite _ (fun _ => ?_) (fun _ => record)
  exact (Uniform.writeSTi 0 (by decide) v).bind (fun _ => record)

end Kernel.Proofs.Direct.UserInstr.Fx
