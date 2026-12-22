import Kernel.Proofs.UserInstrX87EvenRound

namespace Kernel.Proofs.Direct.UserInstr.Fx.X87Even
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

macro "x87_flag" : tactic => `(tactic| first
  | exact Kernel.Proofs.Direct.UserInstr.Fx.X87Even.flagged_false _
  | assumption)

macro "x87_index" : tactic => `(tactic| first
  | decide
  | exact X86Proofs.unsigned_range _ rfl)

macro_rules | `(tactic| x87_bind_rule X86.Helpers.FP87.Add) => `(tactic|
  refine Kernel.Proofs.Direct.UserInstr.Fx.Uniform.bind
    (Kernel.Proofs.Direct.UserInstr.Fx.X87Even.add _ _ _ (by x87_flag)) (fun _ => ?_))
macro_rules | `(tactic| x87_bind_rule X86.Helpers.FP87.Multiply) => `(tactic|
  refine Kernel.Proofs.Direct.UserInstr.Fx.Uniform.bind
    (Kernel.Proofs.Direct.UserInstr.Fx.X87Even.multiply _ _ _ (by x87_flag)) (fun _ => ?_))
macro_rules | `(tactic| x87_bind_rule X86.Helpers.FP87.Subtract) => `(tactic|
  refine Kernel.Proofs.Direct.UserInstr.Fx.Uniform.bind
    (Kernel.Proofs.Direct.UserInstr.Fx.X87Even.subtract _ _ _ _ (by x87_flag) (by x87_flag))
    (fun _ => ?_))
macro_rules | `(tactic| x87_bind_rule X86.Helpers.FP87.Divide) => `(tactic|
  refine Kernel.Proofs.Direct.UserInstr.Fx.Uniform.bind
    (Kernel.Proofs.Direct.UserInstr.Fx.X87Even.divide _ _ _ _ (by x87_flag) (by x87_flag))
    (fun _ => ?_))
macro_rules | `(tactic| x87_bind_rule X86.Helpers.FP87.Is_STi_Empty) => `(tactic|
  refine Kernel.Proofs.Direct.UserInstr.Fx.Uniform.bind
    (Kernel.Proofs.Direct.UserInstr.Fx.Uniform.empty _ (by x87_index)) (fun _ => ?_))
macro_rules | `(tactic| x87_bind_rule X86.Helpers.FP87.Read_STi) => `(tactic|
  refine Kernel.Proofs.Direct.UserInstr.Fx.Uniform.bind
    (Kernel.Proofs.Direct.UserInstr.Fx.Uniform.readSTi _ (by x87_index)) (fun _ => ?_))
macro_rules | `(tactic| x87_bind_rule X86.Helpers.ST_write) => `(tactic|
  refine Kernel.Proofs.Direct.UserInstr.Fx.Uniform.bind
    (Kernel.Proofs.Direct.UserInstr.Fx.Uniform.writeSTi _ (by x87_index) _) (fun _ => ?_))
macro_rules | `(tactic| x87_leaf_rule X86.Helpers.ST_write) => `(tactic|
  exact Kernel.Proofs.Direct.UserInstr.Fx.Uniform.writeSTi _ (by x87_index) _)
macro_rules | `(tactic| x87_bind_rule X86.Helpers.FP87.Pop) => `(tactic|
  refine Kernel.Proofs.Direct.UserInstr.Fx.Uniform.bind
    Kernel.Proofs.Direct.UserInstr.Fx.Uniform.pop (fun _ => ?_))
macro_rules | `(tactic| x87_leaf_rule X86.Helpers.FP87.Pop) => `(tactic|
  exact Kernel.Proofs.Direct.UserInstr.Fx.Uniform.pop)
macro_rules | `(tactic| x87_bind_rule X86.Helpers.FP87.Is_Unmasked_Pre_Computation_Exception) => `(tactic|
  refine Kernel.Proofs.Direct.UserInstr.Fx.Uniform.bind
    (Kernel.Proofs.Direct.UserInstr.Fx.Uniform.unmasked _) (fun _ => ?_))
macro_rules | `(tactic| x87_bind_rule X86.Helpers.FP87.Process_Exceptions) => `(tactic|
  refine Kernel.Proofs.Direct.UserInstr.Fx.Uniform.bind
    (Kernel.Proofs.Direct.UserInstr.Fx.Uniform.process _) (fun _ => ?_))
macro_rules | `(tactic| x87_bind_rule modify) => `(tactic|
  refine Kernel.Proofs.Direct.UserInstr.Fx.Uniform.bind
    (Kernel.Proofs.Direct.UserInstr.Fx.Uniform.modify _ (fun _ => ⟨rfl,rfl,.refl _,id⟩)
      (fun _ _ => rfl)) (fun _ => ?_))
macro_rules | `(tactic| x87_leaf_rule modify) => `(tactic|
  exact Kernel.Proofs.Direct.UserInstr.Fx.Uniform.modify _ (fun _ => ⟨rfl,rfl,.refl _,id⟩)
    (fun _ _ => rfl))
macro_rules | `(tactic| x87_leaf_rule X86.Helpers.FP87.Update_Instruction_Info) => `(tactic|
  exact Kernel.Proofs.Direct.UserInstr.Fx.Uniform.info ‹_› _ _ _ _ _
    (fun h => absurd h (by decide)))

variable (x y : F80_Type) (i j : BitVec 3) (m : BitVec 2) (d : Bool)

theorem fadd : Uniform (Instructions.Operations.FADD x y i j m : Action _) := by
  unfold Instructions.Operations.FADD
  x87_run

theorem fsub : Uniform (Instructions.Operations.FSUB x y i j m : Action _) := by
  unfold Instructions.Operations.FSUB
  x87_run

theorem fsubr : Uniform (Instructions.Operations.FSUBR x y i j m : Action _) := by
  unfold Instructions.Operations.FSUBR
  x87_run

theorem fmul : Uniform (Instructions.Operations.FMUL x y i j m : Action _) := by
  unfold Instructions.Operations.FMUL
  x87_run

theorem fdiv : Uniform (Instructions.Operations.FDIV x y i j m : Action _) := by
  unfold Instructions.Operations.FDIV
  x87_run

theorem fdivr : Uniform (Instructions.Operations.FDIVR x y i j m : Action _) := by
  unfold Instructions.Operations.FDIVR
  x87_run

variable {y d} (hd : Flagged y d)
include hd

theorem faddConvert : Uniform (Instructions.Operations.FADD_Convert x y d : Action _) := by
  unfold Instructions.Operations.FADD_Convert
  x87_run

theorem fsubConvert : Uniform (Instructions.Operations.FSUB_Convert x y d : Action _) := by
  unfold Instructions.Operations.FSUB_Convert
  x87_run

theorem fsubrConvert : Uniform (Instructions.Operations.FSUBR_Convert x y d : Action _) := by
  unfold Instructions.Operations.FSUBR_Convert
  x87_run

theorem fmulConvert : Uniform (Instructions.Operations.FMUL_Convert x y d : Action _) := by
  unfold Instructions.Operations.FMUL_Convert
  x87_run

theorem fdivConvert : Uniform (Instructions.Operations.FDIV_Convert x y d : Action _) := by
  unfold Instructions.Operations.FDIV_Convert
  x87_run

theorem fdivrConvert : Uniform (Instructions.Operations.FDIVR_Convert x y d : Action _) := by
  unfold Instructions.Operations.FDIVR_Convert
  x87_run

omit hd

macro_rules | `(tactic| x87_bind_rule X86.Instructions.Operations.FADD) => `(tactic|
  refine Kernel.Proofs.Direct.UserInstr.Fx.Uniform.bind
    (Kernel.Proofs.Direct.UserInstr.Fx.X87Even.fadd _ _ _ _ _) (fun _ => ?_))
macro_rules | `(tactic| x87_bind_rule X86.Instructions.Operations.FSUB) => `(tactic|
  refine Kernel.Proofs.Direct.UserInstr.Fx.Uniform.bind
    (Kernel.Proofs.Direct.UserInstr.Fx.X87Even.fsub _ _ _ _ _) (fun _ => ?_))
macro_rules | `(tactic| x87_bind_rule X86.Instructions.Operations.FSUBR) => `(tactic|
  refine Kernel.Proofs.Direct.UserInstr.Fx.Uniform.bind
    (Kernel.Proofs.Direct.UserInstr.Fx.X87Even.fsubr _ _ _ _ _) (fun _ => ?_))
macro_rules | `(tactic| x87_bind_rule X86.Instructions.Operations.FMUL) => `(tactic|
  refine Kernel.Proofs.Direct.UserInstr.Fx.Uniform.bind
    (Kernel.Proofs.Direct.UserInstr.Fx.X87Even.fmul _ _ _ _ _) (fun _ => ?_))
macro_rules | `(tactic| x87_bind_rule X86.Instructions.Operations.FDIV) => `(tactic|
  refine Kernel.Proofs.Direct.UserInstr.Fx.Uniform.bind
    (Kernel.Proofs.Direct.UserInstr.Fx.X87Even.fdiv _ _ _ _ _) (fun _ => ?_))
macro_rules | `(tactic| x87_bind_rule X86.Instructions.Operations.FDIVR) => `(tactic|
  refine Kernel.Proofs.Direct.UserInstr.Fx.Uniform.bind
    (Kernel.Proofs.Direct.UserInstr.Fx.X87Even.fdivr _ _ _ _ _) (fun _ => ?_))

variable [inst : Bindings] (env : Walk.PlatformControls inst) (ip : Addr)
  (c : Instruction_Context) (r b : BitVec 3) (op : BitVec 8)
include env

macro "x87_reg_form" : tactic => `(tactic| (
  try dsimp only
  apply Kernel.Proofs.Direct.UserInstr.Fx.Sets.guard
  refine Kernel.Proofs.Direct.UserInstr.Fx.Uniform.checkPending.thenSets (fun _ => ?_)
  refine (Kernel.Proofs.Direct.UserInstr.Fx.Uniform.readSTi _ (by x87_index)).thenSets (fun _ => ?_)
  refine (Kernel.Proofs.Direct.UserInstr.Fx.Uniform.readSTi _ (by x87_index)).thenSets (fun _ => ?_)
  refine (Kernel.Proofs.Direct.UserInstr.Fx.Sets.next _).thenUniform (fun _ => ?_)
  x87_run))

theorem setsFaddSt0 : Sets ip (Instructions.FADD_ST0_X87 ip c m r b op) := by
  unfold Instructions.FADD_ST0_X87
  x87_reg_form

theorem setsFsubSt0 : Sets ip (Instructions.FSUB_ST0_X87 ip c m r b op) := by
  unfold Instructions.FSUB_ST0_X87
  x87_reg_form

theorem setsFsubrSt0 : Sets ip (Instructions.FSUBR_ST0_X87 ip c m r b op) := by
  unfold Instructions.FSUBR_ST0_X87
  x87_reg_form

theorem setsFmulSt0 : Sets ip (Instructions.FMUL_ST0_X87 ip c m r b op) := by
  unfold Instructions.FMUL_ST0_X87
  x87_reg_form

theorem setsFdivSt0 : Sets ip (Instructions.FDIV_ST0_X87 ip c m r b op) := by
  unfold Instructions.FDIV_ST0_X87
  x87_reg_form

theorem setsFdivrSt0 : Sets ip (Instructions.FDIVR_ST0_X87 ip c m r b op) := by
  unfold Instructions.FDIVR_ST0_X87
  x87_reg_form

theorem setsFaddSti : Sets ip (Instructions.FADD_X87_ST0 ip c m r b op) := by
  unfold Instructions.FADD_X87_ST0
  x87_reg_form

theorem setsFsubSti : Sets ip (Instructions.FSUB_X87_ST0 ip c m r b op) := by
  unfold Instructions.FSUB_X87_ST0
  x87_reg_form

theorem setsFsubrSti : Sets ip (Instructions.FSUBR_X87_ST0 ip c m r b op) := by
  unfold Instructions.FSUBR_X87_ST0
  x87_reg_form

theorem setsFmulSti : Sets ip (Instructions.FMUL_X87_ST0 ip c m r b op) := by
  unfold Instructions.FMUL_X87_ST0
  x87_reg_form

theorem setsFdivSti : Sets ip (Instructions.FDIV_X87_ST0 ip c m r b op) := by
  unfold Instructions.FDIV_X87_ST0
  x87_reg_form

theorem setsFdivrSti : Sets ip (Instructions.FDIVR_X87_ST0 ip c m r b op) := by
  unfold Instructions.FDIVR_X87_ST0
  x87_reg_form

theorem setsFaddp : Sets ip (Instructions.FADDP_X87_ST0 ip c m r b op) := by
  unfold Instructions.FADDP_X87_ST0
  x87_reg_form

theorem setsFsubp : Sets ip (Instructions.FSUBP_X87_ST0 ip c m r b op) := by
  unfold Instructions.FSUBP_X87_ST0
  x87_reg_form

theorem setsFsubrp : Sets ip (Instructions.FSUBRP_X87_ST0 ip c m r b op) := by
  unfold Instructions.FSUBRP_X87_ST0
  x87_reg_form

theorem setsFmulp : Sets ip (Instructions.FMULP_X87_ST0 ip c m r b op) := by
  unfold Instructions.FMULP_X87_ST0
  x87_reg_form

theorem setsFdivp : Sets ip (Instructions.FDIVP_X87_ST0 ip c m r b op) := by
  unfold Instructions.FDIVP_X87_ST0
  x87_reg_form

theorem setsFdivrp : Sets ip (Instructions.FDIVRP_X87_ST0 ip c m r b op) := by
  unfold Instructions.FDIVRP_X87_ST0
  x87_reg_form

end Kernel.Proofs.Direct.UserInstr.Fx.X87Even
