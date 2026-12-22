import Kernel.Proofs.UserInstrX87OddPartial

namespace Kernel.Proofs.Direct.UserInstr.X87Odd
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open Fx
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
set_option backward.isDefEq.lazyWhnfCore false
set_option pp.structureInstances false

theorem quietOk (x : F80_Type)
    (h : fp87Class x = .FP87_Class_SNaN ∨ fp87Class x = .FP87_Class_QNaN) :
    ∃ v, FP87.Quietize_NaN x = .ok v := by
  have hb : ((fp87Class x == .FP87_Class_SNaN) || (fp87Class x == .FP87_Class_QNaN)) = true := by
    rcases h with h | h <;> rw [h] <;> rfl
  simp only [FP87.Quietize_NaN,classify_eq,FloatTotal.ok_bind,pure_bind,assert_of_true hb]
  exact ⟨_,rfl⟩

theorem pliftM_ok_bind {α β : Type} (v : α) (f : α → PAction β) :
    (liftM (Except.ok v : Except (Runtime.Error Empty) α) >>= f : PAction β) = f v := rfl

theorem Uniform.dmRead : Uniform (FP87_Control.DM : Action _) :=
  Uniform.read (v := fun s => Runtime.BitSlice.get s.FP87_Control 1 1) (fun _ => rfl)
    (fun _ _ => rfl)

set_option hygiene false in
local macro "p_rest" : tactic => `(tactic| (
  (try unfold FP87_Status.setSF)
  (try unfold FP87_Status.setC0)
  (try unfold FP87_Status.setC1)
  (try unfold FP87_Status.setC2)
  (try unfold FP87_Status.setC3)
  repeat' first
  | with_reducible refine PUniform.total ?_
  | (with_reducible refine PUniform.getThen _ (fun _ _ => ?_) (fun _ => ?_)); rfl
  | with_reducible refine PUniform.bind ?_ (fun _ => ?_)
  | with_reducible refine PUniform.ite _ (fun _ => ?_) (fun _ => ?_)
  | with_reducible exact PUniform.pure _
  | exact PUniform.exp2m1 (exp2m1Total d) _
  | (refine PUniform.lift (quietOk _ (.inl ?_)); assumption)
  | (refine PUniform.lift (quietOk _ (.inr ?_)); assumption)
  | exact PUniform.readOf _ (by decide)
  | exact PUniform.lift ⟨_,rfl⟩
  | with_reducible exact Uniform.recordAny env _ _
  | exact Uniform.info env _ _ false _ _ (fun h => nomatch h)
  | (with_reducible refine Uniform.getThen _ (fun _ _ => ?_) (fun _ => ?_)); rfl
  | with_reducible refine Uniform.bind ?_ (fun _ => ?_)
  | with_reducible refine Uniform.ite _ (fun _ => ?_) (fun _ => ?_)
  | with_reducible exact Uniform.pure _
  | with_reducible exact Uniform.pop
  | with_reducible exact Uniform.push
  | with_reducible exact Uniform.fswBit _ _
  | with_reducible exact Uniform.process _
  | with_reducible exact Uniform.unspecified _ (by decide)
  | with_reducible exact Uniform.writeSTi 0 (by decide) _
  | with_reducible exact Uniform.writeSTi 1 (by decide) _
  | with_reducible exact Uniform.empty 0 (by decide)
  | with_reducible exact Uniform.empty 1 (by decide)
  | with_reducible exact Uniform.empty 7 (by decide)
  | with_reducible exact Uniform.unmasked _
  | with_reducible exact Uniform.zeroOk (by decide)
  | with_reducible exact Uniform.dmRead
  | dsimp only
  | split))

variable [inst : Bindings] {i : Fin 16} {s : BusCpu}

theorem PSets.f2xm1 (d : DecoderState inst i s) (env : Walk.PlatformControls inst) (ip : Addr)
    (c : Instruction_Context) (m : BitVec 2) (r b : BitVec 3) (op : BitVec 8) :
    PSets ip (Instructions.F2XM1 ip c m r b op) := by
  unfold Instructions.F2XM1 Instructions.Operations.F2XM1 FP87.Power2Minus_One
  simp only [classify_eq,pliftM_ok_bind]
  apply PSets.guard c
  refine (PUniform.total Uniform.checkPending).thenPSets (fun _ => ?_)
  refine (PUniform.total (Uniform.readSTi 0 (by decide))).thenPSets (fun _ => ?_)
  refine (PSets.next ip).thenPUniform (fun _ => ?_)
  p_rest

variable {ip : Addr} {c : Instruction_Context} {n j k : Nat} {b : BitVec 8} {keep : Bool}

end Kernel.Proofs.Direct.UserInstr.X87Odd
