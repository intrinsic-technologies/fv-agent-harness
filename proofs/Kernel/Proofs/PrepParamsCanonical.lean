import Kernel.Proofs.PrepParamsDecimal

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.PrepParams
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.World Kernel.Spec.Platform
open Kernel.Spec.GrubBoot
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2800000

structure Accumulated (l : Loader) (x : View) (pc a : Addr) (xs : List UInt8)
    (i k : Nat) (y : View) : Prop where
  cursor : Cursor l x pc a xs y
  idx : y.regs[0] = bump i
  acc : y.regs[12] = bump k

variable {w : InitialWorld} {l : Loader} {e : PlatformEnv} {x y : View}
variable {pc a : Addr} {i k : Nat} {xs ds : List UInt8}

omit [Kernel.Proofs.NetworkConfig] in
theorem epoch_digit (e : PlatformEnv) (j : Nat) (hj : j < ds.length) :
    (epochText e ds)[6+j]? = ds[j]? := by
  have size : timeTag.length = 6 := by decide +kernel
  rw [epochText,List.getElem?_append_left (by simp [size] <;> omega),
    List.getElem?_append_left (by simp [size] <;> omega),
    List.getElem?_append_right (by omega),size,Nat.add_sub_cancel_left]

omit [Kernel.Proofs.NetworkConfig] in
theorem epoch_delimiter (e : PlatformEnv) (ds : List UInt8) :
    (epochText e ds)[6+ds.length]? = some 32 := by
  have size : timeTag.length = 6 := by decide +kernel
  rw [epochText,List.getElem?_append_left (by simp [size]),
    List.getElem?_append_right (by simp [size]),List.length_append,size,Nat.sub_self]
  rfl

theorem Accumulated.range (s : Accumulated l x pc a xs i k y) (lt : i < xs.length) :
    condHolds 4#4 (cmpSpec ((bump i).setWidth 32) ((bump xs.length).setWidth 32)) = false := by
  refine (cmp_je _ _).trans (beq_eq_false_iff_ne.mpr ?_)
  intro eq
  have num := congrArg BitVec.toNat eq
  rw [n32 (Nat.lt_trans lt s.cursor.small),n32 s.cursor.small] at num
  exact Nat.ne_of_lt lt num

theorem DecimalState.nonempty (s : DecimalState l x 0x20afbb a xs i k y)
    (pos : 6 < i) (lt : i < xs.length) :
    PrepCert.Cert w l 4 y
      (Accumulated l x (if i < 8 then 0x20b0d0 else 0x20b0b9) a xs i k) := by
  have small := Nat.lt_trans lt s.cursor.small
  have nz : condHolds 5#4 (cmpSpec ((bump i).setWidth 32) 6#32) = true := by
    refine (neq_branch _ _).trans ?_
    rw [beq_eq_false_iff_ne.mpr (short_ne (j := 6) small (by decide) (Nat.ne_of_gt pos))]
    rfl
  have test : condHolds 2#4 (cmpSpec ((bump i).setWidth 32) 8#32) = decide (i < 8) := by
    refine (cmp_jb _ _).trans ?_
    rw [n32 small]
    rfl
  apply PrepCert.Cert.atPc s.cursor.ip
  prep_step ip20afbb with [s.idx]
  prep_jcc_near ip20afbe to 0x20b0b4 else 0x20afc4
  prep_regs [nz]
  prep_step ip20b0b4 with [s.idx]
  prep_jcc ip20b0b7 to 0x20b0d0 else 0x20b0b9
  simp only [test,decide_eq_true_eq]
  apply PrepCert.Cert.done
  exact ⟨s.cursor.same rfl rfl rfl,s.idx,s.acc⟩

theorem Accumulated.single (s : Accumulated l x 0x20b0d0 a xs i k y) (lt : i < xs.length) :
    PrepCert.Cert w l 2 y (Accumulated l x 0x20b0d9 a xs i k) := by
  have test := s.range lt
  apply PrepCert.Cert.atPc s.cursor.ip
  prep_step ip20b0d0 with [PrepMap.cmpReg32X,s.idx,s.cursor.len]
  prep_jcc_near ip20b0d3 to 0x20afc4 else 0x20b0d9
  prep_regs [test]
  apply PrepCert.Cert.done
  exact ⟨s.cursor.same rfl rfl rfl,s.idx,s.acc⟩

theorem Accumulated.multiple (s : Accumulated l x 0x20b0b9 a xs i k y)
    (many : 8 ≤ i) (lt : i < xs.length) (first : xs[6]? ≠ some 48) :
    PrepCert.Cert w l 5 y (Accumulated l x 0x20b0d9 a xs i k) := by
  have c := s.cursor
  have test := s.range lt
  have six : 6 < xs.length := by omega
  have ne : xs[6].toBitVec ≠ 48#8 := by
    intro eq
    apply first
    rw [List.getElem?_eq_getElem six]
    exact congrArg some (UInt8.toBitVec_inj.mp eq)
  have notZero : condHolds 5#4 (cmpSpec xs[6].toBitVec 48#8) = true := by
    refine (neq_branch _ _).trans ?_
    rw [beq_eq_false_iff_ne.mpr ne]
    rfl
  have byte : memLoad y.ram (a + 6#64) 8 = xs[6].toBitVec := c.bytes.load six
  apply PrepCert.Cert.atPc c.ip
  prep_step ip20b0b9
  prep_step ip20b0bb with [PrepMap.cmpReg32X,s.idx,c.len]
  prep_jcc_near ip20b0be to 0x20afc6 else 0x20b0c4
  prep_regs [test]
  prep_step ip20b0c4 with [PrepCert.Form.cmpMemImm8X,loadForm,ReadAction.eval,c.src,byte]
  · exact c.bytes.read six
  prep_jcc ip20b0c9 to 0x20b0d9 else 0x20b0cb
  simp only [notZero,ite_true]
  apply PrepCert.Cert.done
  refine ⟨?_,by simpa using s.idx,by simpa using s.acc⟩
  refine c.retain rfl rfl ?_ ?_ ?_ ?_ ?_ ?_ <;> simp

def canonCost (i : Nat) := 4 + (if i < 8 then 2 else 5)

theorem DecimalState.canonical (digits : Decimal ds k)
    (s : DecimalState l x 0x20afbb a (epochText e ds) (6+ds.length) k y) :
    PrepCert.Cert w l (canonCost (6+ds.length)) y
      (Accumulated l x 0x20b0d9 a (epochText e ds) (6+ds.length) k) := by
  have lt := (List.getElem?_eq_some_iff.mp (epoch_delimiter e ds)).choose
  have pos := digits.canonical.1
  unfold canonCost
  refine (s.nonempty (by omega) lt).bind ?_
  intro z h
  by_cases one : 6 + ds.length < 8
  · rw [ite_eq_left one] at h ⊢
    exact h.single lt
  · rw [ite_eq_right one] at h ⊢
    refine h.multiple (by omega) lt ?_
    have first : (epochText e ds)[6]? = ds[0]? := epoch_digit e 0 pos
    rw [first]
    exact digits.canonical.2.2 (by omega)

end Kernel.Proofs.Direct.PrepParams
