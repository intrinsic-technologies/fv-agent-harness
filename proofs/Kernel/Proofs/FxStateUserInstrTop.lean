import Kernel.Proofs.FxStateUserInstrForm
import Kernel.Proofs.FxStateUserInstrInfo

namespace Kernel.Proofs.Direct.UserInstr.Fx
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 260000
set_option backward.isDefEq.lazyWhnfCore false

def modRM (m : BitVec 2) (r b : BitVec 3) : BitVec 8 :=
  Runtime.concatBits (leftSize := 5) (rightSize := 3)
    (Runtime.concatBits (leftSize := 2) (rightSize := 3) m r) b

variable [inst : Bindings]

def record (op mr : BitVec 8) : Action Unit := do
  FP87.Update_Instruction_Info op mr false (← Null_Segment (← get).DS) (← Std.Bits.Zero 64)

theorem Uniform.record (env : Walk.PlatformControls inst) (op mr : BitVec 8) :
    Uniform (Fx.record op mr) := by
  unfold Fx.record
  refine Uniform.getThen _ (fun _ _ => rfl) ?_
  intro s
  refine Uniform.bind (Uniform.lift (nullSegment_eq s.DS)) (fun seg => ?_)
  simp only [stdZero_eq_pure (size := 64) (by decide),pure_bind]
  exact Uniform.info env op mr false seg 0 (fun bad => by contradiction)

theorem Sets.stack (ip : Addr) (c : Instruction_Context) (op mr : BitVec 8)
    (env : Walk.PlatformControls inst) {m : Action Unit} (run : Uniform m) :
    Sets ip (do
      if c.lock_prefix_present then liftM Report_Invalid_Opcode
      if !(← FP87.Is_Enabled) then liftM Report_Not_Available_Exception
      FP87.Check_For_Pending_Unmasked_Floating_Point_Exceptions
      modify ({ · with Next_IP := ip })
      m
      record op mr) := by
  apply Sets.guard c
  refine Uniform.checkPending.thenSets (fun _ => ?_)
  refine (Sets.next ip).thenUniform (fun _ => ?_)
  exact run.bind (fun _ => Uniform.record env op mr)

variable (env : Walk.PlatformControls inst) (ip : Addr) (c : Instruction_Context)
  (m : BitVec 2) (r b : BitVec 3) (op : BitVec 8)
include env

theorem Sets.ffree : Sets ip (Instructions.FFREE_X87 ip c m r b op) :=
  Sets.stack ip c op (modRM m r b) env (Uniform.ffree b)

theorem Sets.ffreep : Sets ip (Instructions.FFREEP_X87 ip c m r b op) := by
  unfold Instructions.FFREEP_X87
  apply Sets.guard c
  refine Uniform.checkPending.thenSets (fun _ => ?_)
  refine (Sets.next ip).thenUniform (fun _ => ?_)
  exact (Uniform.ffree b).bind (fun _ => Uniform.pop.bind
    (fun _ => Uniform.record env op (modRM m r b)))

theorem Sets.fdecstp : Sets ip (Instructions.FDECSTP ip c m r b op) :=
  Sets.stack ip c op (modRM m r b) env Uniform.fdecstp

theorem Sets.fincstp : Sets ip (Instructions.FINCSTP ip c m r b op) :=
  Sets.stack ip c op (modRM m r b) env Uniform.fincstp

theorem Sets.fnop : Sets ip (Instructions.FNOP ip c m r b op) :=
  Sets.stack ip c op (modRM m r b) env Uniform.fnop

end Kernel.Proofs.Direct.UserInstr.Fx
