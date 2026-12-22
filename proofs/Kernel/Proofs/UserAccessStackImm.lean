import Kernel.Proofs.UserAccessStackStep
import Kernel.Proofs.UserInstrOperands

namespace Kernel.Proofs.Direct.UserAccess
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
set_option backward.isDefEq.lazyWhnfCore false
set_option pp.maxSteps 360

variable [inst : Bindings] {s : BusCpu} {i : Fin 16} {n : Nat}
  {c : Instruction_Context} {ip : Addr}

private def byteBody (a : Addr) (c : Instruction_Context) (width : Int) :
    UserInstr.Prefix.SM Unit := do
  let src ← Std.Bits.Sign_Extend (source_size := 8) (← Mem_Fetch a 8) width
  if c.lock_prefix_present then
    liftM Report_Invalid_Opcode
  Next_IP.assign (← Std.Bits.Add_int (n := 64) a 1)
  Instructions.Operations.PUSH width src

private def wideBody (a : Addr) (c : Instruction_Context) (width sz : Int) :
    UserInstr.Prefix.SM Unit := do
  let src ← Std.Bits.Sign_Extend (source_size := sz) (← Mem_Fetch a sz) width
  if c.lock_prefix_present then
    liftM Report_Invalid_Opcode
  Next_IP.assign (← Std.Bits.Add_int (n := 64) a (← Std.Integer.Positive_Divide sz 8))
  Instructions.Operations.PUSH width src

theorem pushByte (h : StackReady inst i s) (d : UserInstr.DecoderState inst i s) (mode : c.is_mode64 = true)
    (low : ip.toNat < 2^46) :
    StackStep i s n (Instructions.PUSH_IMMb (ip + 1#64) c) := by
  change StackStep i s n (byteBody (ip + 1#64) c (stackWidth c))
  obtain ⟨w,size,eq⟩ := stackSize mode
  rw [eq]
  unfold byteBody
  refine StackStep.bind (d.fetch _ 8 (by decide)) ?_
  intro x j
  have can := UserInstr.Canonical.next low (k := 2) (by decide)
  refine StackStep.form can (StackForm.ofRun c.lock_prefix_present ?_
    (((h.after j).next _).push (x.signExtend w) size))
  intro z _
  have hw : (↑(8 : Int).toNat : Int) ≤ w := by unfold StackSize at size; omega
  rw [stdSignExtend_eq_pure _ (by decide) hw]
  rw [show ip + BitVec.ofNat 64 2 = (ip + 1#64) + 1#64 by rw [BitVec.add_assoc]; rfl]
  cases c.lock_prefix_present <;> rfl

private theorem wideStep (h : StackReady inst i s) (d : UserInstr.DecoderState inst i s)
    (c : Instruction_Context) (low : ip.toNat < 2^46) {w src : Nat}
    (size : StackSize w) (bytes : src = 16 ∨ src = 32) (le : src ≤ w) :
    StackStep i s n (wideBody (ip + 1#64) c w src) := by
  unfold wideBody
  refine StackStep.bind (d.fetch _ src (by omega)) ?_
  intro x j
  have can := UserInstr.Canonical.next low (k := 1 + src/8) (by omega)
  have add : ip + BitVec.ofNat 64 (1 + src/8) =
      (ip + 1#64) + BitVec.ofNat 64 (src/8) := by
    rcases bytes with rfl|rfl <;> rw [BitVec.add_assoc] <;> rfl
  rw [add] at can
  refine StackStep.form can (StackForm.ofRun c.lock_prefix_present ?_
    (((h.after j).next _).push (x.signExtend w) size))
  intro z _
  rw [stdSignExtend_eq_pure (n := src) _ (by omega) (by omega : (↑(src : Int).toNat : Int) ≤ w)]
  simp only [pure_bind]
  cases c.lock_prefix_present
  · simp only [Bool.false_eq_true,↓reduceIte]
    spec_bind_with (divide src z)
    have inc : Std.Bits.Add_int (n := 64) (ip + 1#64) (↑(src/8 : Nat)) =
        .ok ((ip + 1#64) + BitVec.ofNat 64 (src/8)) := by
      rw [stdAddInt_eq_ok _ _ (by decide),BitVec.ofInt_natCast]
      rfl
    spec_bind_with (liftM_run_of_ok inc z)
    rfl
  · rfl

theorem pushWide (h : StackReady inst i s) (d : UserInstr.DecoderState inst i s) (mode : c.is_mode64 = true)
    (low : ip.toNat < 2^46) :
    StackStep i s n (Instructions.PUSH_IMMz (ip + 1#64) c) := by
  change StackStep i s n (wideBody (ip + 1#64) c (stackWidth c) (Std.Integer.Min (stackWidth c) 32))
  rcases stackWidth_cases mode with eq|eq <;> rw [eq]
  · exact wideStep h d c low (w := 16) (src := 16) (.inl rfl) (.inl rfl) (by decide)
  · exact wideStep h d c low (w := 64) (src := 32) (.inr (.inr rfl)) (.inr rfl) (by decide)

end Kernel.Proofs.Direct.UserAccess
