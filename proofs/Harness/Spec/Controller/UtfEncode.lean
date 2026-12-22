import Harness.Spec.Controller.UtfScalar

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
namespace JobChannel.Controller.UTF8

variable {x y z w : UInt8} {ys raw : Bytes}

theorem asciiChar (small : x.toNat < 128) : ∃ c, String.utf8EncodeChar c = [x] := by
  let c := Char.ofNatAux x.toNat (by unfold Nat.isValidChar; omega)
  have value : c.val.toNat = x.toNat := rfl
  refine ⟨c,?_⟩
  simp only [String.utf8EncodeChar,value,ite_eq_left (show x.toNat ≤ 127 by omega),UInt8.ofNat_toNat]

theorem twoChar (lo : 194 ≤ x.toNat) (hi : x.toNat < 224) (hy : Continuation y) :
    ∃ c, String.utf8EncodeChar c = [x,y] := by
  unfold Continuation at hy
  let v := (x.toNat - 192)*64 + (y.toNat - 128)
  let c := Char.ofNatAux v (by unfold Nat.isValidChar; omega)
  have value : c.val.toNat = v := rfl
  refine ⟨c,?_⟩
  simp only [String.utf8EncodeChar,value,ite_eq_right (show ¬v ≤ 127 by omega),
    ite_eq_left (show v ≤ 2047 by omega),List.cons.injEq,and_true]
  constructor <;> apply UInt8.toNat_inj.mp <;> rw [UInt8.toNat_ofNat'] <;> omega

theorem threeChar (lo : 224 ≤ x.toNat) (hi : x.toNat < 240)
    (hy : Continuation y) (hz : Continuation z) (lower : x.toNat = 224 → 160 ≤ y.toNat)
    (upper : x.toNat = 237 → y.toNat < 160) :
    ∃ c, String.utf8EncodeChar c = [x,y,z] := by
  unfold Continuation at hy hz
  let v := (x.toNat - 224)*4096 + (y.toNat - 128)*64 + (z.toNat - 128)
  let c := Char.ofNatAux v (by unfold Nat.isValidChar; omega)
  have value : c.val.toNat = v := rfl
  refine ⟨c,?_⟩
  simp only [String.utf8EncodeChar,value,ite_eq_right (show ¬v ≤ 127 by omega),
    ite_eq_right (show ¬v ≤ 2047 by omega),ite_eq_left (show v ≤ 65535 by omega),
    List.cons.injEq,and_true]
  refine ⟨?_,?_,?_⟩ <;> apply UInt8.toNat_inj.mp <;> rw [UInt8.toNat_ofNat'] <;> omega

theorem fourChar (lo : 240 ≤ x.toNat) (hi : x.toNat ≤ 244)
    (hy : Continuation y) (hz : Continuation z) (hw : Continuation w)
    (lower : x.toNat = 240 → 144 ≤ y.toNat) (upper : x.toNat = 244 → y.toNat < 144) :
    ∃ c, String.utf8EncodeChar c = [x,y,z,w] := by
  unfold Continuation at hy hz hw
  let v := (x.toNat - 240)*262144 + (y.toNat - 128)*4096 + (z.toNat - 128)*64 + (w.toNat - 128)
  let c := Char.ofNatAux v (by unfold Nat.isValidChar; omega)
  have value : c.val.toNat = v := rfl
  refine ⟨c,?_⟩
  simp only [String.utf8EncodeChar,value,ite_eq_right (show ¬v ≤ 127 by omega),
    ite_eq_right (show ¬v ≤ 2047 by omega),ite_eq_right (show ¬v ≤ 65535 by omega),
    List.cons.injEq,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> apply UInt8.toNat_inj.mp <;> rw [UInt8.toNat_ofNat'] <;> omega

end JobChannel.Controller.UTF8
