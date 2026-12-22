import Kernel.Proofs.PrepParamsTime

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.PrepParams
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.World Kernel.Spec.Platform
open Kernel.Spec.GrubBoot
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2700000

variable {w : InitialWorld} {l : Loader} {x y : View} {a : Addr} {i k d : Nat}
variable {xs : List UInt8} {ch : UInt8}

theorem DecimalState.fetch (s : DecimalState l x 0x20af86 a xs i k y)
    (atIdx : xs[i]? = some ch) (stop : Bool)
    (test : condHolds 7#4 (cmpSpec (ch.toBitVec + 0xd0#8) 9#8) = stop) :
    PrepCert.Cert w l 7 y (fun z =>
      DecimalState l x (if stop then 0x20afbb else 0x20af9a) a xs i k z ∧
      z.regs[2].setWidth 8 = ch.toBitVec + 0xd0#8) := by
  have c := s.cursor
  have lt := (List.getElem?_eq_some_iff.mp atIdx).choose
  have small := Nat.lt_trans lt c.small
  have byte : memLoad y.ram (a + bump i) 8 = ch.toBitVec :=
    byte_load ((c.bytes.byte i lt).trans atIdx)
  have cmp : condHolds 3#4 (cmpSpec ((bump i).setWidth 32)
      ((bump xs.length).setWidth 32)) = false := by
    refine (cmp_jae _ _).trans ?_
    rw [n32 small,n32 c.small]
    exact decide_eq_false (Nat.not_le_of_lt lt)
  apply PrepCert.Cert.atPc c.ip
  prep_step ip20af86 with [PrepMap.cmpReg32X,s.idx,c.len]
  prep_jcc ip20af89 to 0x20afbb else 0x20af8b
  simp only [cmp,Bool.false_eq_true,ite_false]
  prep_step ip20af8b with [s.idx,wide32 small]
  prep_step ip20af8d with [PrepCert.Form.read8X,loadForm,ReadAction.eval,c.src,byte]
  · exact c.bytes.read lt
  prep_step ip20af92 with [PrepCert.Form.addByte,byteAlu]
  prep_step ip20af95 with [PrepCert.Form.cmpByte,low_byte]
  prep_jcc ip20af98 to 0x20afbb else 0x20af9a
  simp only [test]
  apply PrepCert.Cert.done
  refine ⟨⟨?_,by simpa using s.idx,by simpa using s.acc,by simpa using s.threshold⟩,
    by simp [low_byte]⟩
  refine c.retain rfl rfl ?_ ?_ ?_ ?_ ?_ ?_ <;> simp

theorem DecimalState.digit (s : DecimalState l x 0x20af86 a xs i k y)
    (atIdx : xs[i]? = some (PrepParams.digit d)) (hd : d < 10) :
    PrepCert.Cert w l 7 y (fun z =>
      DecimalState l x 0x20af9a a xs i k z ∧ z.regs[2].setWidth 8 = BitVec.ofNat 8 d) := by
  obtain ⟨value,cmp⟩ := decimal_value hd
  change (PrepParams.digit d).toBitVec + 0xd0#8 = BitVec.ofNat 8 d at value
  refine (s.fetch atIdx false (by rw [value]; exact cmp)).weaken ?_
  exact fun _ post => ⟨post.1,post.2.trans value⟩

theorem DecimalState.space (s : DecimalState l x 0x20af86 a xs i k y)
    (atIdx : xs[i]? = some 32) :
    PrepCert.Cert w l 7 y (DecimalState l x 0x20afbb a xs i k) := by
  exact (s.fetch atIdx true (by decide +kernel)).weaken fun _ post => post.1

end Kernel.Proofs.Direct.PrepParams
