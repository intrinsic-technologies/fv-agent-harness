import Kernel.Proofs.PrepNmiUserInstrTarget
import X86Proofs.Instructions.Loop.Operation

namespace Kernel.Proofs.Direct.UserInstr.Branch
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open scoped X86.Machine.Hardware X86.Runtime.Syntax
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.maxSteps 500

def counter (sz : Int) (s : BusCpu) : Addr :=
  if sz == 32 then ((rcx.read s).setWidth 32 - 1).setWidth 64 else rcx.read s - 1

def countRegs (sz : Int) (s : BusCpu) : Runtime.Array 32 Addr :=
  (rcx.write s (counter sz s)).GPR

def decideLoop {n : Nat} (kind : Instruction_Loop_Type) (count : BitVec n) (flags : Addr) : Bool :=
  match kind with
  | .LOOP => !(count == 0)
  | .LOOPE => strictAnd (!(count == 0)) (flags.extractLsb' 6 1 == 1)
  | .LOOPNE => strictAnd (!(count == 0)) (flags.extractLsb' 6 1 == 0)

def countTake (sz : Int) (kind : Instruction_Loop_Type) (s : BusCpu) : Bool :=
  if sz == 32 then decideLoop kind ((rcx.read s).setWidth 32 - 1) s.RFLAGS
  else decideLoop kind (rcx.read s - 1) s.RFLAGS

def zeroTake (sz : Int) (s : BusCpu) : Bool :=
  if sz == 32 then (rcx.read s).setWidth 32 == 0#32 else rcx.read s == 0#64

variable [inst : Bindings] {t : BusCpu} {disp : BitVec 8}

set_option hygiene false in
local macro "count_operation " w:num val:term:max write:ident : tactic => `(tactic| (
  have hsub : (liftM (Std.Bits.Subtract_int (n := $w) $val 1) :
      Runtime.SpecM X86.Exception BusCpu (BitVec $w)).run t = (.ok ($val - 1),t) := rfl
  have hzero (v : BitVec $w) : (liftM (Std.Bits.Is_Zero (size := $w) v) :
      Runtime.SpecM X86.Exception BusCpu Bool).run t = (.ok (v == 0),t) := rfl
  have hzf : (RFLAGS.ZF : Runtime.SpecM X86.Exception BusCpu (BitVec 1)).run t =
      (.ok (t.RFLAGS.extractLsb' 6 1),t) := rfl
  spec_bind_rfl
  spec_bind_rfl
  spec_bind_with (rcx_run t)
  refine (specM_bind_run _ _ hsub).trans ?_
  cases kind
  case' LOOP =>
    refine (specM_bind_run _ _ (hzero _)).trans ?_
    refine (specM_bind_run _ _ (s := t) (value := countTake $w .LOOP t) rfl).trans ?_
  case' LOOPE =>
    refine (specM_bind_run _ _ (hzero _)).trans ?_
    refine (specM_bind_run _ _ hzf).trans ?_
    refine (specM_bind_run _ _ (s := t) (value := countTake $w .LOOPE t) rfl).trans ?_
  case' LOOPNE =>
    refine (specM_bind_run _ _ (hzero _)).trans ?_
    refine (specM_bind_run _ _ hzf).trans ?_
    refine (specM_bind_run _ _ (s := t) (value := countTake $w .LOOPNE t) rfl).trans ?_
  all_goals
    generalize countTake _ _ _ = b
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact ($write t _).trans rfl
    · simp only [↓reduceIte]
      spec_bind_with (get_run t)
      refine (specM_bind_run _ _ (s := t) (value := disp.signExtend 64) rfl).trans ?_
      spec_bind_with (relativeBranchWrap_run t _ _ (in64BitMode_of_flatCode64 flat m.lma))
      spec_bind_with (get_run t)
      spec_bind_with (RunNmi.check m flat (RunNmi.canonical_of_48 _ ok))
      spec_bind_with (branchNear_run t _)
      exact ($write _ _).trans rfl))

theorem count64 (m : Walk.Machine inst t) (flat : FlatCode64 t.CS)
    (kind : Instruction_Loop_Type) (ctx : Instruction_Context)
    (ok : Is_Canonical_Wrt_Position (BitVec.add t.Next_IP (disp.signExtend 64)) 48 = .ok true) :
    (X86.Instructions.Operations.LOOP kind 64 8 ctx disp).run t =
      (.ok (),branchState {t with GPR := countRegs 64 t} (countTake 64 kind t) t.Next_IP
        (BitVec.add t.Next_IP (disp.signExtend 64))) := by
  unfold X86.Instructions.Operations.LOOP
  simp only [bitSlice_get_bits_self]
  count_operation 64 (rcx.read t) writeRCX64_run

theorem count32 (m : Walk.Machine inst t) (flat : FlatCode64 t.CS)
    (kind : Instruction_Loop_Type) (ctx : Instruction_Context)
    (ok : Is_Canonical_Wrt_Position (BitVec.add t.Next_IP (disp.signExtend 64)) 48 = .ok true) :
    (X86.Instructions.Operations.LOOP kind 32 8 ctx disp).run t =
      (.ok (),branchState {t with GPR := countRegs 32 t} (countTake 32 kind t) t.Next_IP
        (BitVec.add t.Next_IP (disp.signExtend 64))) := by
  unfold X86.Instructions.Operations.LOOP
  simp only [bitSliceGet_zero (N := 32) (by decide) (by decide), Int.reduceToNat]
  count_operation 32 ((rcx.read t).setWidth 32) writeRCX32_run

set_option hygiene false in
local macro "zero_operation " w:num : tactic => `(tactic| (
  spec_bind_rfl
  spec_bind_rfl
  spec_bind_with (rcx_run t)
  refine (specM_bind_run _ _ (s := t) (value := zeroTake $w t) rfl).trans ?_
  cases zeroTake $w t
  · rfl
  · simp only [↓reduceIte]
    spec_bind_with (get_run t)
    spec_bind_with (signExtend64_run _ _)
    spec_bind_with (relativeBranchWrap_run t _ _ (in64BitMode_of_flatCode64 flat m.lma))
    spec_bind_with (get_run t)
    spec_bind_with (RunNmi.check m flat (RunNmi.canonical_of_48 _ ok))
    exact branchNear_run t _))

theorem zeroCount (m : Walk.Machine inst t) (flat : FlatCode64 t.CS)
    (ctx : Instruction_Context) {sz : Int} (sizes : sz = 32 ∨ sz = 64)
    (ok : Is_Canonical_Wrt_Position (BitVec.add t.Next_IP (disp.signExtend 64)) 48 = .ok true) :
    (X86.Instructions.Operations.JCXZ 64 sz ctx (disp.signExtend 64)).run t =
      (.ok (),branchState t (zeroTake sz t) t.Next_IP
        (BitVec.add t.Next_IP (disp.signExtend 64))) := by
  rcases sizes with rfl | rfl
  · unfold X86.Instructions.Operations.JCXZ
    simp only [bitSliceGet_zero (N := 32) (by decide) (by decide), Int.reduceToNat]
    zero_operation 32
  · unfold X86.Instructions.Operations.JCXZ
    simp only [bitSlice_get_bits_self]
    zero_operation 64

end Kernel.Proofs.Direct.UserInstr.Branch
