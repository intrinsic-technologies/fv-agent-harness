import Kernel.Proofs.FxStatePlan

namespace Kernel.Proofs.Direct.FxState.Save
open X86 X86.Helpers X86.Machine X86Proofs
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 360000
set_option backward.isDefEq.lazyWhnfCore false

def offset (k : Int) : Nat :=
  match k.toNat with
  | 0 => 0 | 1 => 415 | 2 => 0 | 3 => 2 | 4 => 4 | 5 => 6 | 6 => 8 | 7 => 16
  | 8 => 12 | 9 => 20 | 18 => 28 | 19 => 24
  | j => if j < 18 then 32 + (j-10)*16 else 160 + (j-20)*16

def width (k : Int) : Nat :=
  match k.toNat with
  | 0 => 128 | 1 => 8 | 2 | 3 | 4 | 5 | 8 | 9 => 16
  | 6 | 7 => 64 | 18 | 19 => 32
  | j => if j < 18 then 80 else 128

def enabled (k : Int) : Bool := !(k == 8 || k == 9)

def request (a : Addr) (k : Int) : FXSAVE_Write_Request :=
  ⟨k,a + BitVec.ofNat 64 (offset k),width k⟩

set_option exponentiation.threshold 392 in
private theorem request_eq (i : Fin 36) (a : Addr) :
    Emulate_FXSAVE_Write_Request i.val true a 64 reserved 0 = .ok (request a i.val) := by
  let addr := a + BitVec.ofNat 64 (offset i.val)
  refine Eq.trans (b := Except.ok ⟨i.val, BitVec.ofNat 64 (addr.extractLsb' 0 64).toNat,
    width i.val⟩) ?_ ?_
  · dsimp only [addr]
    finite_cases i <;> rfl
  · have hz : BitVec.ofNat 64 (addr.extractLsb' 0 64).toNat = addr := by simp
    rw [hz]
    rfl

theorem requests (a : Addr) (k : Int) (hk : 0 ≤ k ∧ k ≤ 35) :
    Runtime.Unsigned (Runtime.BitSlice.get order (k*6) 6) = k ∧
    Emulate_FXSAVE_Write_Enabled k true 3 = .ok (enabled k) ∧
    Emulate_FXSAVE_Write_Request k true a 64 reserved 0 = .ok (request a k) ∧
    offset k + width k/8 ≤ 416 := by
  have aux (i : Fin 36) :
      Emulate_FXSAVE_Write_Enabled i.val true 3 = .ok (enabled i.val) := by
    finite_cases i <;> rfl
  have fits : ∀ i : Fin 36, offset i.val + width i.val/8 ≤ 416 := by decide +kernel
  let i : Fin 36 := ⟨k.toNat,by omega⟩
  have e : k = (i.val : Int) := by dsimp [i]; omega
  rw [e]
  exact ⟨order_at i,aux i,request_eq i a,fits i⟩

end Kernel.Proofs.Direct.FxState.Save
