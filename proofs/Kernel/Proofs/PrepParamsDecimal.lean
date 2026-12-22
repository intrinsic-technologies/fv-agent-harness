import Kernel.Proofs.PrepParamsOverflow

namespace Kernel.Proofs.Direct.PrepParams
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.World Kernel.Spec.Platform
open Kernel.Spec.GrubBoot
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3200000

variable {w : InitialWorld} {l : Loader} {x y : View} {a : Addr} {i k d : Nat}
variable {xs ds : List UInt8}

theorem inc_small (hi : i < 256) :
    (((bump i).setWidth 32 + 1#32).setWidth 64) = bump (i+1) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth,BitVec.toNat_add,n32 hi,bump,addr_nat (by omega)]
  simp only [BitVec.reduceToNat]
  omega

theorem one_ne (af : Bool) : condHolds 5#4 (testSpec af 1#8 1#8) = true := by
  cases af <;> decide +kernel

variable [Kernel.Proofs.NetworkConfig]

theorem DecimalState.update (s : DecimalState l x 0x20afa9 a xs i k y)
    (dx : y.regs[2] = bump d) (lt : i < xs.length) :
    PrepCert.Cert w l 6 y (DecimalState l x 0x20af86 a xs (i+1) (k*10+d)) := by
  have small := Nat.lt_trans lt s.cursor.small
  apply PrepCert.Cert.atPc s.cursor.ip
  prep_step ip20afa9 with [s.acc]
  prep_step ip20afad with [dx,epoch_lea]
  prep_step ip20afb1 with [s.idx,inc_small small]
  prep_step ip20afb3 with [PrepCert.Form.immByte,byteWrite]
  prep_step ip20afb5 with [PrepCert.Form.testBytes,low_byte]
  prep_jcc ip20afb7 to 0x20af86 else 0x20afb9
  simp only [one_ne,ite_true]
  apply PrepCert.Cert.done
  refine ⟨?_,by simp,by simpa using epoch_lea k d,by simpa using s.threshold⟩
  refine s.cursor.retain rfl rfl ?_ ?_ ?_ ?_ ?_ ?_ <;> simp

def digitCost (k : Nat) := 7 + checkCost k + 6

theorem DecimalState.cycle (s : DecimalState l x 0x20af86 a xs i k y)
    (atIdx : xs[i]? = some (PrepParams.digit d)) (hd : d < 10) (ok : Fits k d) :
    PrepCert.Cert w l (digitCost k) y (DecimalState l x 0x20af86 a xs (i+1) (k*10+d)) := by
  have lt := (List.getElem?_eq_some_iff.mp atIdx).choose
  unfold digitCost
  refine ((s.digit atIdx hd).bind (k := checkCost k)
    (R := fun z => DecimalState l x 0x20afa9 a xs i k z ∧ z.regs[2] = bump d)
    (fun _ p => p.1.checked p.2 hd ok)).bind ?_
  exact fun _ p => p.1.update p.2 lt

theorem Decimal.run (digits : Decimal ds k) (w : InitialWorld) (l : Loader) :
    ∃ n, ∀ {x y : View} {a : Addr} {xs : List UInt8} {i : Nat},
      (∀ j, j < ds.length → xs[i+j]? = ds[j]?) →
      DecimalState l x 0x20af86 a xs i 0 y →
      PrepCert.Cert w l n y (DecimalState l x 0x20af86 a xs (i + ds.length) k) := by
  induction digits with
  | @first d hd =>
    refine ⟨digitCost 0,?_⟩
    intro x y a xs i h s
    have atIdx : xs[i]? = some (PrepParams.digit d) := h 0 (by simp)
    simpa only [Nat.zero_mul,Nat.zero_add,List.length_singleton] using
      (s.cycle (w := w) atIdx hd ((fits_iff hd).mpr (by omega)))
  | @step ds k d _ _ hd ok ih =>
    obtain ⟨n,run⟩ := ih
    refine ⟨n + digitCost k,?_⟩
    intro x y a xs i h s
    have bytes : ∀ j, j < ds.length → xs[i+j]? = ds[j]? := by
      intro j hj
      rw [h j (by simp <;> omega),List.getElem?_append_left hj]
    have atIdx : xs[i+ds.length]? = some (PrepParams.digit d) := by
      rw [h ds.length (by simp),List.getElem?_append_right (Nat.le_refl _),Nat.sub_self]
      rfl
    rw [List.length_append,List.length_singleton,← Nat.add_assoc]
    exact (run bytes s).bind fun _ t => t.cycle atIdx hd ok

end Kernel.Proofs.Direct.PrepParams
