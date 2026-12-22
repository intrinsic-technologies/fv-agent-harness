import Kernel.Proofs.Fetch

namespace Kernel.Proofs.Direct.UserAccess

open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open scoped X86.Machine.Hardware X86.Runtime.Syntax
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

def canonical48 (v : Addr) : Bool :=
  if v.extractLsb' 47 1 == 0 then v.extractLsb' 48 16 == 0
  else v.extractLsb' 48 16 == BitVec.allOnes 16

theorem position (v : Addr) :
    Is_Canonical_Wrt_Position v 48 = .ok (canonical48 v) := by
  change (if v.extractLsb' 47 1 == 0 then Except.ok (v.extractLsb' 48 16 == 0)
    else Except.ok (v.extractLsb' 48 16 == BitVec.allOnes 16)) = _
  unfold canonical48
  split <;> rfl

def endpoints (v : Addr) (n : Nat) : Bool :=
  strictAnd (canonical48 v) (canonical48 (v + BitVec.ofNat 64 n - 1#64))

variable [inst : Bindings] {s : BusCpu}

theorem canonical (h : Walk.Machine inst s) (v : Addr) (n : Nat) (hn : 0 < n) (ignore : Bool) :
    (Is_Canonical_Wrt_Paging_Mode v ((n : Int)*8) ignore).run s = (.ok (endpoints v n),s) := by
  have pg : (X86.CR0.PG (exception := X86.Exception)).run s = (.ok (1#1),s) := by
    change (Except.ok (s.CR0.extractLsb' 31 1),s) = _
    rw [h.cr0]; rfl
  have pae : X86.CR4.PAE.run s = (.ok (1#1),s) := by
    change (Except.ok (s.CR4.extractLsb' 5 1),s) = _
    rw [h.cr4]; rfl
  have la : X86.CR4.LA57.run s = (.ok (0#1),s) := by
    change (Except.ok (s.CR4.extractLsb' 12 1),s) = _
    rw [h.cr4]; rfl
  obtain ⟨b,hb⟩ := h.env.features s CPUID_LAM_Encoding
  have report : CPUID_LAM.run s = (.ok b,s) := readCPUIDFeature_run hb
  have div : (Std.Integer.Positive_Divide ((n : Int)*8) 8 : Walk.Action Int).run s =
      (.ok (n : Int),s) := by
    rw [stdPositiveDivide_eq_pure (by omega : 0 ≤ (n : Int)*8) (by decide),
      show (n : Int)*8/8 = n by omega]
    rfl
  have add : Std.Bits.Add_int (n := 64) v (n : Int) = .ok (v + BitVec.ofNat 64 n) := by
    rw [stdAddInt_eq_ok (n := 64) _ _ (by decide)]
    simp
  have sub : Std.Bits.Subtract_int (n := 64) (v + BitVec.ofNat 64 n) 1 =
      .ok (v + BitVec.ofNat 64 n - 1#64) := stdSubtractInt_eq_ok _ _ (by decide)
  unfold Is_Canonical_Wrt_Paging_Mode
  spec_bind_with pg
  spec_bind_with pae
  spec_bind_with (show (get : Walk.Action BusCpu).run s = (.ok s,s) from rfl)
  rw [h.lme]
  spec_bind_rfl!
  spec_bind_with report
  by_cases hm : (b and not ignore) = true
  · simp only [hm, beq_iff_eq, show (n : Int)*8 ≠ 0 by omega,↓reduceIte]
    spec_bind_with (h.set_lam v)
    spec_bind_with div
    spec_bind_with (liftM_run_of_ok add s)
    spec_bind_with (liftM_run_of_ok sub s)
    spec_bind_with report
    rw [ite_eq_left hm]
    spec_bind_with (h.set_lam _)
    spec_bind_with la
    spec_bind_with (liftM_run_of_ok (position v) s)
    spec_bind_with (liftM_run_of_ok (position _) s)
    rfl
  · simp only [hm, beq_iff_eq, show (n : Int)*8 ≠ 0 by omega,↓reduceIte]
    spec_bind_rfl
    spec_bind_with div
    spec_bind_with (liftM_run_of_ok add s)
    spec_bind_with (liftM_run_of_ok sub s)
    spec_bind_with report
    rw [ite_eq_right hm]
    spec_bind_rfl
    spec_bind_with la
    spec_bind_with (liftM_run_of_ok (position v) s)
    spec_bind_with (liftM_run_of_ok (position _) s)
    rfl

abbrev Fault := X86.Runtime.Error X86.Exception

def gp : Fault := .raised (.Exception_Info ⟨GP_Exception,0,0⟩)
def ss : Fault := .raised (.Exception_Info ⟨SS_Exception,0,0⟩)

structure SegmentOK (seg : Segment) (off a : Addr) : Prop extends SegAccess seg off a where
  stack : seg.is_stack.isSome
  task : Is_Task_Segment seg = .ok false

omit inst in
theorem nullSegment (seg : Segment) (hc : seg.is_code.isSome)
    (hm : seg.is_64bit_mode_data_segment.isSome) (hs : seg.is_stack.isSome) (ip : Addr) :
    SegmentOK (nullDataSegment seg) ip ip :=
  ⟨SegAccess.nullData seg hc hm ip,hs,
    (show Is_Task_Segment (nullDataSegment seg) = Is_Task_Segment (flatData true) from rfl).trans
      (by rfl)⟩

def linearize (l : Address_Translation) (a : Addr) : Address_Translation :=
  { l with linear_address := a, is_implicit_supervisor_mode_access := false }

def linearResult (l : Address_Translation) (a : Addr) (align : Memory_Alignment_Type) :
    Except Fault Address_Translation :=
  if align == .Explicitly_Aligned && !((a.toNat : Int) % l.num_bytes == 0) then .error gp
  else if endpoints a l.num_bytes.toNat then .ok (linearize l a)
  else if l.segment.is_stack == some true then .error ss else .error gp

set_option hygiene false in
local macro "finish_linear" : tactic =>
  `(tactic| (
    rw [specM_bind_run _ _ mode]
    simp only [↓reduceIte]
    rw [specM_bind_run _ _ hc]
    cases he : endpoints a l.num_bytes.toNat
    · simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨b,hb⟩ := Option.isSome_iff_exists.mp hs.stack
      rw [hb,hs.task]
      cases b <;> rfl
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rw [specM_bind_run _ _ (h.lass _)]
      rfl))

theorem linear (h : Walk.Machine inst s) (flat : FlatCode64 s.CS)
    (l : Address_Translation) (a : Addr) (hs : SegmentOK l.segment l.offset a)
    (hp : 0 < l.num_bytes) (align : Memory_Alignment_Type) (fetch : Bool) :
    (Translate_Logical_To_Linear l align s.CS fetch).run s = (linearResult l a align,s) := by
  have mode := flat.is64Bit s h.lma
  have hy := liftM_run_of_ok hs.system s
  have hc : (Is_Canonical_Wrt_Paging_Mode a (l.num_bytes*8) fetch).run s =
      (.ok (endpoints a l.num_bytes.toNat),s) := by
    have he := canonical h a l.num_bytes.toNat (by omega) fetch
    rw [Int.toNat_of_nonneg (by omega : 0 ≤ l.num_bytes)] at he
    exact he
  unfold Translate_Logical_To_Linear linearResult
  rw [specM_bind_run _ _ (hs.linear s s.CS flat h.lma), specM_bind_run _ _ hy]
  cases align with
  | Normal_Alignment =>
    simp only [show (Memory_Alignment_Type.Normal_Alignment ==
        Memory_Alignment_Type.Explicitly_Aligned : Bool) = false from rfl,
      Bool.false_and, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
    rw [specM_bind_run _ _ h.align]
    obtain ⟨c, hcode⟩ := Option.isSome_iff_exists.mp hs.code
    have hread : (Runtime.readInitialized l.segment.is_code :
        Walk.Action Bool).run s = (.ok c,s) := by rw [hcode]; rfl
    obtain ⟨_,hn⟩ := hs.null
    rw [specM_bind_run _ _ hread, specM_bind_run _ _ hy, specM_bind_run _ _ mode,
      specM_bind_run _ _ (liftM_run_of_ok hn s)]
    simp only [HAnd.hAnd, AndOp.and, strictAnd, HOr.hOr, OrOp.or, strictOr,
      Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    finish_linear
  | Explicitly_Unaligned =>
    simp only [show (Memory_Alignment_Type.Explicitly_Unaligned ==
        Memory_Alignment_Type.Explicitly_Aligned : Bool) = false from rfl,
      show (Memory_Alignment_Type.Explicitly_Unaligned ==
        Memory_Alignment_Type.Normal_Alignment : Bool) = false from rfl,
      Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    finish_linear
  | Explicitly_Aligned =>
    simp only [beq_self_eq_true, Bool.true_and, ↓reduceIte]
    rw [specM_bind_run _ _ (liftM_run_of_ok (isAligned_eq a hp) s)]
    split
    · rfl
    · finish_linear

end Kernel.Proofs.Direct.UserAccess
