import Kernel.Proofs.UserInstrX87OddDFRegister
import Kernel.Proofs.UserInstrX87OddToFloat
import Kernel.Proofs.UserInstrX87OddRestore
import Kernel.Proofs.FxStateUserInstrCompare
import X86Proofs.Step.Decode.Legacy0OpcodeD9

namespace Kernel.Proofs.Direct.UserInstr.X87Odd
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open Fx
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
set_option backward.isDefEq.lazyWhnfCore false
set_option pp.structureInstances false

theorem Uniform.closed {α : Type} {m : Action α} (h : ∃ v, ∀ s, m.run s = (.ok v,s)) :
    Uniform m := by
  obtain ⟨v,hv⟩ := h
  exact Uniform.value hv

theorem Uniform.assertTop (v : BitVec 3) :
    Uniform (Runtime.assert (decide (Runtime.Unsigned v < 8)) : Action Unit) := by
  have h : ∀ v : BitVec 3, decide (Runtime.Unsigned v < 8) = true := by decide
  exact Uniform.assertOk (h v)

theorem Uniform.assertTopNonneg (v : BitVec 3) :
    Uniform (Runtime.assert (decide (0 ≤ Runtime.Unsigned v)) : Action Unit) := by
  have h : ∀ v : BitVec 3, decide (0 ≤ Runtime.Unsigned v) = true := by decide
  exact Uniform.assertOk (h v)

set_option hygiene false in
local macro "constant_value" : tactic => `(tactic| (
  first
  | exact Uniform.liftOk ⟨_,rfl⟩
  | (refine Uniform.roundMode.bind (fun _ => ?_)
     repeat' first
      | exact Uniform.closed ⟨_,fun _ => rfl⟩
      | dsimp only
      | split)))

set_option hygiene false in
local macro "x87_rest" : tactic => `(tactic| (
  (try unfold FP87_Status.setSF)
  (try unfold FP87_Status.setC0)
  (try unfold FP87_Status.setC1)
  (try unfold FP87_Status.setC2)
  (try unfold FP87_Status.setC3)
  repeat' first
  | with_reducible exact Uniform.recordAny env _ _
  | (with_reducible refine Uniform.getThen _ (fun _ _ => ?_) (fun _ => ?_)); rfl
  | with_reducible refine Uniform.bind ?_ (fun _ => ?_)
  | with_reducible refine Uniform.ite _ (fun _ => ?_) (fun _ => ?_)
  | with_reducible exact Uniform.pure _
  | with_reducible exact Uniform.pop
  | with_reducible exact Uniform.push
  | with_reducible exact Uniform.fswBit _ _
  | with_reducible exact Uniform.process _
  | with_reducible exact Uniform.unspecified 1 (by decide)
  | with_reducible exact Uniform.writeSTi 0 (by decide) _
  | with_reducible exact Uniform.writeSTi _ (unsigned_range _ rfl) _
  | with_reducible exact Uniform.empty 0 (by decide)
  | with_reducible exact Uniform.empty 7 (by decide)
  | with_reducible exact Uniform.indefinite
  | with_reducible exact Uniform.unmasked _
  | with_reducible exact Uniform.zeroOk (by decide)
  | with_reducible exact Uniform.st 0 (by decide)
  | with_reducible exact Uniform.top
  | with_reducible exact Uniform.getFP _
  | with_reducible exact Uniform.assertTop _
  | with_reducible exact Uniform.assertTopNonneg _
  | with_reducible exact Uniform.lift (classify_eq _)
  | exact Uniform.liftOk (Fx.Arith.compare _ _ _ _ (fun h => by contradiction))
  | exact Uniform.liftOk ⟨_,rfl⟩
  | dsimp only
  | split))

variable [inst : Bindings]

set_option hygiene false in
local macro "reg_form" : tactic => `(tactic| (
  apply Sets.guard c
  refine Uniform.checkPending.thenSets (fun _ => ?_)
  first
  | refine (Uniform.readSTi 0 (by decide)).thenSets (fun _ => ?_)
  | refine (Uniform.st 0 (by decide)).thenSets (fun _ => ?_)
  | skip
  refine (Sets.next ip).thenUniform (fun _ => ?_)
  x87_rest))

theorem Sets.fxchD9 (env : Walk.PlatformControls inst) (ip : Addr) (c : Instruction_Context)
    (m : BitVec 2) (r b : BitVec 3) (op : BitVec 8) :
    Sets ip (Instructions.FXCH_ST0_X87 ip c m r b op) := by
  unfold Instructions.FXCH_ST0_X87
  apply Sets.guard c
  refine Uniform.checkPending.thenSets (fun _ => ?_)
  refine (Uniform.st 0 (by decide)).thenSets (fun x => ?_)
  refine (Uniform.st _ (unsigned_range b rfl).2).thenSets (fun y => ?_)
  refine (Sets.next ip).thenUniform (fun _ => ?_)
  refine (Uniform.fxch x y _).bind ?_
  rintro ⟨r1,r2,wr⟩
  cases wr
  · simp only [↓reduceIte,Bool.false_eq_true]
    x87_rest
  · simp only [↓reduceIte]
    x87_rest

theorem Sets.fstpnce (env : Walk.PlatformControls inst) (ip : Addr) (c : Instruction_Context)
    (m : BitVec 2) (r b : BitVec 3) (op : BitVec 8) :
    Sets ip (Instructions.FSTPNCE_X87_ST0 ip c m r b op) := by
  unfold Instructions.FSTPNCE_X87_ST0 Instructions.Operations.FSTPNCE
  reg_form

theorem Sets.fchs (env : Walk.PlatformControls inst) (ip : Addr) (c : Instruction_Context)
    (m : BitVec 2) (r b : BitVec 3) (op : BitVec 8) :
    Sets ip (Instructions.FCHS ip c m r b op) := by
  unfold Instructions.FCHS Instructions.Operations.FCHS
  reg_form

theorem Sets.fabs (env : Walk.PlatformControls inst) (ip : Addr) (c : Instruction_Context)
    (m : BitVec 2) (r b : BitVec 3) (op : BitVec 8) :
    Sets ip (Instructions.FABS ip c m r b op) := by
  unfold Instructions.FABS Instructions.Operations.FABS
  reg_form

theorem Sets.ftst (env : Walk.PlatformControls inst) (ip : Addr) (c : Instruction_Context)
    (m : BitVec 2) (r b : BitVec 3) (op : BitVec 8) :
    Sets ip (Instructions.FTST ip c m r b op) := by
  unfold Instructions.FTST Instructions.Operations.FTST
  reg_form

theorem Sets.fxam (env : Walk.PlatformControls inst) (ip : Addr) (c : Instruction_Context)
    (m : BitVec 2) (r b : BitVec 3) (op : BitVec 8) :
    Sets ip (Instructions.FXAM ip c m r b op) := by
  unfold Instructions.FXAM Instructions.Operations.FXAM
  reg_form

set_option hygiene false in
local macro "const_form" : tactic => `(tactic| (
  unfold Instructions.Operations.FLD_Constant
  refine Uniform.thenSets ?_ (fun _ => ?_)
  · (try unfold FP87.Log2_Ten)
    (try unfold FP87.Log2_e)
    (try unfold FP87.Pi)
    (try unfold FP87.Log10_Two)
    (try unfold FP87.Natural_Log_Two)
    constant_value
  reg_form))

theorem Sets.fldConst (env : Walk.PlatformControls inst) (ip : Addr) (c : Instruction_Context)
    (m : BitVec 2) (r b : BitVec 3) (op : BitVec 8) (which : Fin 7) :
    Sets ip (match which with
      | 0 => Instructions.FLD1 ip c m r b op
      | 1 => Instructions.FLDL2T ip c m r b op
      | 2 => Instructions.FLDL2E ip c m r b op
      | 3 => Instructions.FLDPI ip c m r b op
      | 4 => Instructions.FLDLG2 ip c m r b op
      | 5 => Instructions.FLDLN2 ip c m r b op
      | 6 => Instructions.FLDZ ip c m r b op) := by
  match which with
  | 0 => unfold Instructions.FLD1; const_form
  | 1 => unfold Instructions.FLDL2T; const_form
  | 2 => unfold Instructions.FLDL2E; const_form
  | 3 => unfold Instructions.FLDPI; const_form
  | 4 => unfold Instructions.FLDLG2; const_form
  | 5 => unfold Instructions.FLDLN2; const_form
  | 6 => unfold Instructions.FLDZ; const_form

end Kernel.Proofs.Direct.UserInstr.X87Odd
