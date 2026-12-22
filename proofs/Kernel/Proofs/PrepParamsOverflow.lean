import Kernel.Proofs.PrepParamsFetch

namespace Kernel.Proofs.Direct.PrepParams
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.World Kernel.Spec.Platform
open Kernel.Spec.GrubBoot
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2700000

variable {w : InitialWorld} {l : Loader} {x y : View} {a : Addr} {i k d : Nat}
variable {xs : List UInt8}

def below (k : Nat) := condHolds 5#4 (cmpSpec (bump k) 0x1999999999999999#64)

theorem digit_wide (hd : d < 10) :
    ((BitVec.ofNat 8 d).setWidth 32).setWidth 64 = bump d := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth,BitVec.toNat_setWidth,BitVec.toNat_ofNat,bump,addr_nat (by omega)]
  omega

variable [Kernel.Proofs.NetworkConfig]

theorem DecimalState.bound (s : DecimalState l x 0x20af9a a xs i k y)
    (dl : y.regs[2].setWidth 8 = BitVec.ofNat 8 d) (hd : d < 10) (ok : Fits k d) :
    PrepCert.Cert w l 4 y (fun z =>
      DecimalState l x (if below k then 0x20afa9 else 0x20afa4) a xs i k z ∧
      z.regs[2] = bump d) := by
  have test : condHolds 7#4 (cmpSpec (bump k) 0x1999999999999999#64) = false :=
    (decimal_overflow hd ok).1
  apply PrepCert.Cert.atPc s.cursor.ip
  prep_step ip20af9a with [s.acc,s.threshold]
  prep_jcc ip20af9d to 0x20af80 else 0x20af9f
  simp only [test,Bool.false_eq_true,ite_false]
  prep_step ip20af9f with [PrepCert.Form.extendByte,byteWrite,mergeGPR_32,dl]
  prep_jcc ip20afa2 to 0x20afa9 else 0x20afa4
  apply PrepCert.Cert.done
  refine ⟨⟨?_,by simpa using s.idx,by simpa using s.acc,by simpa using s.threshold⟩,?_⟩
  · refine s.cursor.retain rfl rfl ?_ ?_ ?_ ?_ ?_ ?_ <;> simp
  · simpa using digit_wide hd

theorem DecimalState.lastCheck (s : DecimalState l x 0x20afa4 a xs i k y)
    (dx : y.regs[2] = bump d) (hd : d < 10) (ok : Fits k d) (eq : below k = false) :
    PrepCert.Cert w l 2 y (fun z => DecimalState l x 0x20afa9 a xs i k z ∧
      z.regs[2] = bump d) := by
  have test : condHolds 7#4 (cmpSpec (BitVec.ofNat 8 d) 5#8) = false :=
    (decimal_overflow hd ok).2 eq
  apply PrepCert.Cert.atPc s.cursor.ip
  prep_step ip20afa4 with [PrepCert.Form.cmpByte,dx,bump]
  prep_jcc ip20afa7 to 0x20af80 else 0x20afa9
  simp only [test,Bool.false_eq_true,ite_false]
  apply PrepCert.Cert.done
  exact ⟨⟨s.cursor.same rfl rfl rfl,s.idx,s.acc,s.threshold⟩,dx⟩

def checkCost (k : Nat) : Nat := 4 + (if below k then 0 else 2)

theorem DecimalState.checked (s : DecimalState l x 0x20af9a a xs i k y)
    (dl : y.regs[2].setWidth 8 = BitVec.ofNat 8 d) (hd : d < 10) (ok : Fits k d) :
    PrepCert.Cert w l (checkCost k) y (fun z => DecimalState l x 0x20afa9 a xs i k z ∧
      z.regs[2] = bump d) := by
  unfold checkCost
  refine (s.bound dl hd ok).bind ?_
  rintro z ⟨p,dx⟩
  cases eq : below k with
  | false =>
    simp only [eq,Bool.false_eq_true,ite_false] at p
    exact p.lastCheck dx hd ok eq
  | true =>
    simp only [eq,ite_true] at p
    exact .done ⟨p,dx⟩

end Kernel.Proofs.Direct.PrepParams
