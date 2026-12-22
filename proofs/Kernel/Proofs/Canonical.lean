import Kernel.Proofs.Translate
import X86Proofs.Step.Canonical

namespace Kernel.Proofs.Direct.Walk
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Statement
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

variable [inst : Bindings] {s : BusCpu}

theorem Machine.lass (h : Machine inst s) (l : Address_Translation) :
    (Check_LASS_Violation l).run s = (.ok (),s) := by
  have off : X86.CR4.LASS.run s = (.ok (0#1),s) := by
    change (Except.ok (s.CR4.extractLsb' 27 1),s) = _
    rw [h.cr4]; rfl
  obtain ⟨b,hb⟩ := h.env.features s CPUID_LASS_Encoding
  have report : CPUID_LASS.run s = (.ok b,s) := readCPUIDFeature_run hb
  unfold Check_LASS_Violation
  spec_bind_with report
  spec_bind_with off
  spec_bind_with (show (get : Action BusCpu).run s = (.ok s,s) from rfl)
  cases b <;> rfl

theorem Machine.set_lam (h : Machine inst s) (v : Addr) :
    (Set_LAM_Canonical v).run s = (.ok v,s) := by
  have sup : X86.CR4.LAM_SUP.run s = (.ok (0#1),s) := by
    change (Except.ok (s.CR4.extractLsb' 28 1),s) = _
    rw [h.cr4]; rfl
  have hz (i : Nat) (hi : 38 ≤ i) : s.CR3.extractLsb' i 1 = 0#1 := by
    apply BitVec.eq_of_toNat_eq
    have b := Nat.lt_of_lt_of_le h.cr3 (Nat.pow_le_pow_right (by decide) hi)
    simp [BitVec.extractLsb',Nat.shiftRight_eq_div_pow,Nat.div_eq_of_lt b]
  have u48 : X86.CR3.LAM_U48.run s = (.ok (0#1),s) := by
    change (Except.ok (s.CR3.extractLsb' 62 1),s) = _
    rw [hz _ (by decide)]
  have u57 : X86.CR3.LAM_U57.run s = (.ok (0#1),s) := by
    change (Except.ok (s.CR3.extractLsb' 61 1),s) = _
    rw [hz _ (by decide)]
  unfold Set_LAM_Canonical
  dsimp only
  split
  · spec_bind_with sup
    rfl
  · spec_bind_with u57
    spec_bind_with u48
    rfl

theorem Machine.align (h : Machine inst s) :
    Is_Alignment_Checking_Enabled.run s = (.ok false,s) := by
  have am : (X86.CR0.AM (exception := X86.Exception)).run s = (.ok (0#1),s) := by
    change (Except.ok (s.CR0.extractLsb' 18 1),s) = _
    rw [h.cr0]; rfl
  unfold Is_Alignment_Checking_Enabled
  spec_bind_with (show (get : Action BusCpu).run s = (.ok s,s) from rfl)
  spec_bind_with am
  cases s.CPL == 3 <;> rfl

theorem Machine.canonical (h : Machine inst s) (v : Addr) (n : Nat) (hn : 0 < n)
    (first : Is_Canonical_Wrt_Position v 48 = .ok true)
    (last : Is_Canonical_Wrt_Position (v + BitVec.ofNat 64 n - 1#64) 48 = .ok true)
    (ignore : Bool) :
    (Is_Canonical_Wrt_Paging_Mode v ((n : Int)*8) ignore).run s = (.ok true,s) := by
  have hp : s.CR0.extractLsb' 31 1 = 1 := by rw [h.cr0]; rfl
  have he : s.CR4.extractLsb' 5 1 = 1 := by rw [h.cr4]; rfl
  have hl : s.CR4.extractLsb' 12 1 = 0 := by rw [h.cr4]; rfl
  obtain ⟨b,hb⟩ := h.env.features s CPUID_LAM_Encoding
  have report : CPUID_LAM.run s = (.ok b,s) := readCPUIDFeature_run hb
  cases b with
  | false =>
    exact isCanonicalWrtPagingMode_run_of_position s v n hp he hl h.lme report hn first last ignore
  | true =>
    have pg : (X86.CR0.PG (exception := X86.Exception)).run s = (.ok (1#1),s) :=
      congrArg (fun x => (Except.ok x,s)) hp
    have pae : X86.CR4.PAE.run s = (.ok (1#1),s) := congrArg (fun x => (Except.ok x,s)) he
    have la : X86.CR4.LA57.run s = (.ok (0#1),s) := congrArg (fun x => (Except.ok x,s)) hl
    have hnz : (n : Int)*8 ≠ 0 := by omega
    have hnn : 0 ≤ (n : Int)*8 := by omega
    unfold Is_Canonical_Wrt_Paging_Mode
    spec_bind_with pg
    spec_bind_with pae
    spec_bind_with (show (get : Action BusCpu).run s = (.ok s,s) from rfl)
    rw [h.lme]
    spec_bind_rfl!
    spec_bind_with report
    have div : (Std.Integer.Positive_Divide ((n : Int)*8) 8 : Action Int).run s =
        (.ok (n : Int),s) := by
      rw [stdPositiveDivide_eq_pure hnn (by decide),show (n : Int)*8/8 = n by omega]
      rfl
    have add : Std.Bits.Add_int (n := 64) v (n : Int) = .ok (v + BitVec.ofNat 64 n) := by
      rw [stdAddInt_eq_ok (n := 64) _ _ (by decide)]
      simp
    have sub : Std.Bits.Subtract_int (n := 64) (v + BitVec.ofNat 64 n) 1 =
        .ok (v + BitVec.ofNat 64 n - 1#64) := stdSubtractInt_eq_ok _ _ (by decide)
    simp only [hnz,beq_iff_eq,↓reduceIte]
    cases ignore
    · spec_bind_with (h.set_lam v)
      spec_bind_with div
      spec_bind_with (liftM_run_of_ok add s)
      spec_bind_with (liftM_run_of_ok sub s)
      spec_bind_with report
      spec_bind_with (h.set_lam _)
      spec_bind_with la
      spec_bind_with (liftM_run_of_ok first s)
      spec_bind_with (liftM_run_of_ok last s)
      rfl
    · spec_bind_rfl
      spec_bind_with div
      spec_bind_with (liftM_run_of_ok add s)
      spec_bind_with (liftM_run_of_ok sub s)
      spec_bind_with report
      spec_bind_rfl
      spec_bind_with la
      spec_bind_with (liftM_run_of_ok first s)
      spec_bind_with (liftM_run_of_ok last s)
      rfl

theorem Machine.canonical_low (h : Machine inst s) (v : Addr) (n : Nat)
    (hn : 0 < n) (hi : v.toNat + n ≤ 2^32) (ignore : Bool) :
    (Is_Canonical_Wrt_Paging_Mode v ((n : Int)*8) ignore).run s = (.ok true,s) := by
  apply h.canonical v n hn (isCanonicalWrtPosition48_run_of_low32 v (by omega))
  apply isCanonicalWrtPosition48_run_of_low32
  have hadd := addr_sum v n (by omega)
  rw [BitVec.toNat_sub_of_le (by simp only [BitVec.le_def, BitVec.toNat_ofNat]; omega)]
  simp only [BitVec.toNat_ofNat]
  omega

end Kernel.Proofs.Direct.Walk
