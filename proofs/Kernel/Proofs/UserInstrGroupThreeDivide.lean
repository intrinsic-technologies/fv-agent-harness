import Kernel.Proofs.UserInstrBytes
import X86Proofs.Instructions.Div.Operation
import X86Proofs.Instructions.Idiv.Operation

namespace Kernel.Proofs.Direct.UserInstr.GroupThree
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open scoped X86.Machine.Hardware X86.Runtime.Syntax
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option backward.isDefEq.lazyWhnfCore false
set_option pp.structureInstances false

def de : Prefix.Error := .raised (.Exception_Info ⟨DE_Exception,0,0⟩)

theorem divOver (n T d : Nat) (hd : 0 < d) (h : 2 ^ n ≤ T / d) (hT : T < 2 ^ (n + n)) :
    ((BitVec.ofInt n ((T : Int) / 2 ^ n)).toNat : Int) ≥ (d : Int) := by
  rw [show ((T : Int) / 2 ^ n) = ((T / 2 ^ n : Nat) : Int) by simp, BitVec.ofInt_natCast,
    BitVec.toNat_ofNat]
  have h1 : 2 ^ n * d ≤ T := (Nat.le_div_iff_mul_le hd).mp h
  have h2 : d ≤ T / 2 ^ n :=
    (Nat.le_div_iff_mul_le (Nat.two_pow_pos n)).mpr (by rw [Nat.mul_comm]; exact h1)
  have h3 : T / 2 ^ n < 2 ^ n :=
    (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos n)).mpr (by rw [← Nat.pow_add]; exact hT)
  rw [Nat.mod_eq_of_lt h3]
  exact Int.ofNat_le.mpr h2

set_option hygiene false in
local macro "zero_wide" op:ident rd:ident ra:ident : tactic => `(tactic| (
  first
    | rfl
    | (unfold $op
       simp only [x86_runtime]
       spec_bind_rfl
       spec_bind_with $rd _
       spec_bind_with $ra _
       spec_bind_rfl
       first
         | exact specM_bind_run_error _ _ rfl
         | rfl
         | (split
            · first | exact specM_bind_run_error _ _ rfl | rfl
            · rename_i hc
              exact (hc rfl).elim))))

set_option hygiene false in
local macro "zero_byte" op:ident : tactic => `(tactic| (
  first
    | rfl
    | (unfold $op
       simp only [x86_runtime]
       spec_bind_rfl
       spec_bind_with ax_run _
       spec_bind_rfl
       first
         | exact specM_bind_run_error _ _ rfl
         | rfl
         | (split
            · first | exact specM_bind_run_error _ _ rfl | rfl
            · rename_i hc
              exact (hc rfl).elim))))

set_option hygiene false in
local macro "div_raise" : tactic => `(tactic| (
  first
    | (simp only [hchk, ↓reduceIte, decide_true, x86_runtime]
       first | exact specM_bind_run_error _ _ rfl | rfl)
    | (split
       · first | exact specM_bind_run_error _ _ rfl | rfl
       · rename_i hc
         exact absurd (decide_eq_true hchk) hc)))

set_option hygiene false in
local macro "div_over_wide" rd:ident ra:ident : tactic => `(tactic| (
  simp only [Operand.read_reg64, Operand.read_reg32, Operand.read_reg16] at hchk
  unfold X86.Instructions.Operations.DIV
  simp only [x86_runtime]
  spec_bind_rfl
  spec_bind_with $rd _
  spec_bind_with $ra _
  spec_bind_rfl
  simp only [hx0, Bool.false_eq_true, ↓reduceIte, stdTruncatedDivide_eq_pure _ _ hxi,
    stdTruncatedRemainder_eq_pure _ _ hxi]
  spec_bind_rfl
  spec_bind_rfl
  simp (disch := decide) only [toNat_ofNat_concat]
  div_raise))

theorem divByteError (s : BusCpu) (x : BitVec 8)
    (h : ¬ DivDefined (n := 8) ((Operand.reg 0 : Operand 16).read s) x) :
    (Instructions.Operations.DIV 8 x).run s = (.error de,s) := by
  by_cases hx : x = 0
  · subst hx
    zero_byte X86.Instructions.Operations.DIV
  · have hpos : 0 < x.toNat := by
      have : x.toNat ≠ 0 := fun e => hx (BitVec.eq_of_toNat_eq (by simpa using e))
      omega
    have hx0 : ((x.toNat : Int) == 0) = false := by simp; omega
    have hxi : (x.toNat : Int) ≠ 0 := by omega
    have hq : ¬ ((Operand.reg 0 : Operand 16).read s).toNat / x.toNat < 2 ^ 8 :=
      fun q => h (by unfold DivDefined; exact ⟨hx,q⟩)
    have hchk := divOver 8 _ _ hpos (Nat.not_lt.mp hq) ((Operand.reg 0 : Operand 16).read s).isLt
    simp only [Operand.read_reg16] at hchk
    unfold X86.Instructions.Operations.DIV
    simp only [x86_runtime]
    spec_bind_rfl
    spec_bind_with ax_run _
    spec_bind_rfl
    simp only [hx0, Bool.false_eq_true, ↓reduceIte, stdTruncatedDivide_eq_pure _ _ hxi,
      stdTruncatedRemainder_eq_pure _ _ hxi]
    spec_bind_rfl
    spec_bind_rfl
    div_raise

theorem divWideError (s : BusCpu) (n : Nat) (hn : n = 16 ∨ n = 32 ∨ n = 64) (x : BitVec n)
    (h : ¬ DivDefined ((Operand.reg 2 : Operand n).read s ++ (Operand.reg 0 : Operand n).read s) x) :
    (Instructions.Operations.DIV n x).run s = (.error de,s) := by
  by_cases hx : x = 0
  · subst hx
    rcases hn with rfl | rfl | rfl
    · zero_wide X86.Instructions.Operations.DIV dx_run ax_run
    · zero_wide X86.Instructions.Operations.DIV edx_run eax_run
    · zero_wide X86.Instructions.Operations.DIV rdx_run rax_run
  · have hpos : 0 < x.toNat := by
      have : x.toNat ≠ 0 := fun e => hx (BitVec.eq_of_toNat_eq (by simpa using e))
      omega
    have hx0 : ((x.toNat : Int) == 0) = false := by simp; omega
    have hxi : (x.toNat : Int) ≠ 0 := by omega
    have hq : ¬ ((Operand.reg 2 : Operand n).read s ++ (Operand.reg 0 : Operand n).read s).toNat /
        x.toNat < 2 ^ n :=
      fun q => h (by unfold DivDefined; exact ⟨hx,q⟩)
    have hT := ((Operand.reg 2 : Operand n).read s ++ (Operand.reg 0 : Operand n).read s).isLt
    rw [toNat_append_eq] at hq hT
    have hchk := divOver n _ _ hpos (Nat.not_lt.mp hq) hT
    rcases hn with rfl | rfl | rfl
    · div_over_wide dx_run ax_run
    · div_over_wide edx_run eax_run
    · div_over_wide rdx_run rax_run

set_option hygiene false in
local macro "idiv_over_wide" rd:ident ra:ident : tactic => `(tactic| (
  simp only [Operand.read_reg64, Operand.read_reg32, Operand.read_reg16] at hbad
  unfold X86.Instructions.Operations.IDIV
  simp only [x86_runtime]
  spec_bind_rfl
  spec_bind_with $rd _
  spec_bind_with $ra _
  spec_bind_rfl
  simp only [hx0, Bool.false_eq_true, ↓reduceIte, stdTruncatedDivide_eq_pure _ _ hxi,
    stdTruncatedRemainder_eq_pure _ _ hxi]
  spec_bind_rfl
  spec_bind_rfl
  simp (disch := decide) only [ofNat_concat_eq_append, stdExp_two_eq_ok, liftM_ok]
  spec_bind_rfl
  spec_bind_rfl
  split
  · first | exact specM_bind_run_error _ _ rfl | rfl
  · rename_i hc
    simp [HOr.hOr, OrOp.or, strictOr] at hc hbad
    omega))

theorem idivByteError (s : BusCpu) (x : BitVec 8)
    (h : ¬ IdivDefined (n := 8) ((Operand.reg 0 : Operand 16).read s) x) :
    (Instructions.Operations.IDIV 8 x).run s = (.error de,s) := by
  by_cases hx : x = 0
  · subst hx
    zero_byte X86.Instructions.Operations.IDIV
  · have hxi : x.toInt ≠ 0 := toInt_ne_zero hx
    have hx0 : (x.toInt == 0) = false := by simpa using hxi
    have hbad : ((Operand.reg 0 : Operand 16).read s).toInt.tdiv x.toInt < -2 ^ (8 - 1) ∨
        2 ^ (8 - 1) ≤ ((Operand.reg 0 : Operand 16).read s).toInt.tdiv x.toInt := by
      by_cases h1 : -2 ^ (8 - 1) ≤ ((Operand.reg 0 : Operand 16).read s).toInt.tdiv x.toInt
      · exact .inr (Int.not_lt.mp fun h2 => h (by unfold IdivDefined; exact ⟨hx,h1,h2⟩))
      · exact .inl (Int.not_le.mp h1)
    simp only [Operand.read_reg16] at hbad
    unfold X86.Instructions.Operations.IDIV
    simp only [x86_runtime]
    spec_bind_rfl
    spec_bind_with ax_run _
    spec_bind_rfl
    simp only [hx0, Bool.false_eq_true, ↓reduceIte, stdTruncatedDivide_eq_pure _ _ hxi,
      stdTruncatedRemainder_eq_pure _ _ hxi]
    spec_bind_rfl
    spec_bind_rfl
    simp (disch := decide) only [stdExp_two_eq_ok, liftM_ok]
    spec_bind_rfl
    spec_bind_rfl
    split
    · first | exact specM_bind_run_error _ _ rfl | rfl
    · rename_i hc
      simp [HOr.hOr, OrOp.or, strictOr] at hc hbad
      omega

theorem idivWideError (s : BusCpu) (n : Nat) (hn : n = 16 ∨ n = 32 ∨ n = 64) (x : BitVec n)
    (h : ¬ IdivDefined ((Operand.reg 2 : Operand n).read s ++ (Operand.reg 0 : Operand n).read s) x) :
    (Instructions.Operations.IDIV n x).run s = (.error de,s) := by
  by_cases hx : x = 0
  · subst hx
    rcases hn with rfl | rfl | rfl
    · zero_wide X86.Instructions.Operations.IDIV dx_run ax_run
    · zero_wide X86.Instructions.Operations.IDIV edx_run eax_run
    · zero_wide X86.Instructions.Operations.IDIV rdx_run rax_run
  · have hxi : x.toInt ≠ 0 := toInt_ne_zero hx
    have hx0 : (x.toInt == 0) = false := by simpa using hxi
    have hbad : ((Operand.reg 2 : Operand n).read s ++
          (Operand.reg 0 : Operand n).read s).toInt.tdiv x.toInt < -2 ^ (n - 1) ∨
        2 ^ (n - 1) ≤ ((Operand.reg 2 : Operand n).read s ++
          (Operand.reg 0 : Operand n).read s).toInt.tdiv x.toInt := by
      by_cases h1 : -2 ^ (n - 1) ≤ ((Operand.reg 2 : Operand n).read s ++
          (Operand.reg 0 : Operand n).read s).toInt.tdiv x.toInt
      · exact .inr (Int.not_lt.mp fun h2 => h (by unfold IdivDefined; exact ⟨hx,h1,h2⟩))
      · exact .inl (Int.not_le.mp h1)
    rcases hn with rfl | rfl | rfl
    · idiv_over_wide dx_run ax_run
    · idiv_over_wide edx_run eax_run
    · idiv_over_wide rdx_run rax_run

end Kernel.Proofs.Direct.UserInstr.GroupThree
