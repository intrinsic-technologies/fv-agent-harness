import Kernel.Proofs.UserAccessEnterAccess

namespace Kernel.Proofs.Direct.UserAccess.Enter
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open UserInstr.Prefix (SM Variant)
open scoped X86.Machine.Hardware X86.Runtime.Syntax
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
set_option pp.structureInstances false
set_option pp.maxSteps 350

variable {s : BusCpu} {i : Fin 16} {n : Nat}

private theorem sub (bp : Addr) (n : Nat) :
    Std.Bits.Subtract_int (n := 64) bp (↑(n/8 : Nat)) =
      .ok (bp - BitVec.ofNat 64 (n/8)) := by
  rw [stdSubtractInt_eq_ok _ _ (by decide),BitVec.ofInt_natCast]
  rfl

variable [inst : Bindings]

def copy (n : Nat) (sp bp : Addr) : SM (ForInStep (Addr × Addr)) := do
  let prev ← Std.Bits.Zero_Extend (source_size := 64)
    (← Std.Bits.Subtract_int (n := 64) bp[0 +: 64] (← Std.Integer.Positive_Divide n 8)) 64
  let v ← Logical_Mem_Read (← get).SS
    (← Std.Bits.Zero_Extend (source_size := 64) prev[0 +: 64] 64)
    n .Memory_Read .Normal_Alignment false
  let rsp ← Push_Stack (← get).SS sp (← get).CS n n v false
  pure (.yield (rsp,prev))

theorem Ready.copy (h : Ready inst i s) (size : StackSize n) (sp bp : Addr) :
    Pass i s (Enter.copy n sp bp) := by
  let prev := bp - BitVec.ofNat 64 (n/8)
  unfold Enter.copy
  rw [show Runtime.BitSlice.get bp 0 64 = bp from bitSlice_get_bits_self (w := 64) bp]
  simp only [bitSlice_get_bits_self]
  refine Pass.step _ (fun z _ => divide n z) ?_
  refine Pass.step prev (fun z _ => liftM_run_of_ok (sub bp n) z) ?_
  refine Pass.step prev (fun z _ => zeroExtend_full_run z prev) ?_
  refine Pass.get ?_ (by rintro _ ⟨_,_,_,_,rfl⟩; rfl)
  refine Pass.step prev (fun z _ => zeroExtend_full_run z prev) ?_
  refine Pass.bind h (h.read size prev) ?_
  intro v t ht
  refine Pass.get ?_ (by rintro _ ⟨_,_,_,_,rfl⟩; rfl)
  refine Pass.get ?_ (by rintro _ ⟨_,_,_,_,rfl⟩; rfl)
  refine Pass.bind ht (ht.push size sp v) ?_
  exact fun _ _ _ => .pure _

theorem Ready.copies (h : Ready inst i s) (size : StackSize n) (xs : List Int) (sp bp : Addr) :
    Pass i s (forIn xs (sp,bp) (fun _ p => Enter.copy n p.1 p.2)) :=
  Pass.loop h xs _ _ (fun _ p _ ht => ht.copy size p.1 p.2)

end Kernel.Proofs.Direct.UserAccess.Enter
