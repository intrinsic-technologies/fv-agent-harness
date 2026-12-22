import Kernel.Proofs.DescriptorReadLinear

namespace Kernel.Proofs.Direct.DescriptorRead
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Statement
open scoped X86.Machine.Hardware

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {s : BusCpu} {v : Addr}

def descriptorOffset (sel : Segment_Selector) : Nat :=
  (X86.Runtime.concatBits (leftSize := 13) (rightSize := 3)
    (Segment_Selector.Index sel) (0b000 : X86.Runtime.Bits 3)).toNat

def gdtAddress (sel : Segment_Selector) : Addr :=
  0x1200000#64 + BitVec.ofNat 64 (descriptorOffset sel)

theorem gdt_low (sel : Segment_Selector) (within : descriptorOffset sel + 8 ≤ 64) :
    0x100000 ≤ (gdtAddress sel).toNat ∧ (gdtAddress sel).toNat + 8 ≤ 2^30 := by
  unfold gdtAddress
  rw [addr_sum _ _ (by simp only [BitVec.toNat_ofNat]; omega), BitVec.toNat_ofNat]
  omega

variable [inst : Bindings]

theorem Tables.gdt_address (h : Tables s) (hc : EntryCore inst s) (sel : Segment_Selector)
    (global : Is_Local_Segment_Selector sel = .ok false)
    (within : descriptorOffset sel + 8 ≤ 64) :
    (Calculate_And_Check_Descriptor_Linear_Address sel false false).run s =
      (.ok (gdtAddress sel),s) := by
  obtain ⟨valid,hv⟩ := Option.isSome_iff_exists.mp h.ldtr
  have read : (X86.Runtime.readInitialized s.LDTR.descriptor_valid : Walk.Action Bool).run s =
      (.ok valid,s) := by rw [hv]; rfl
  have add : Std.Bits.Add_int (n := 64) 0x1200000 (descriptorOffset sel) =
      .ok (gdtAddress sel) := by
    rw [stdAddInt_eq_ok _ _ (by decide), BitVec.ofInt_natCast]
    rfl
  have zero : Std.Bits.Add_int (n := 64) (gdtAddress sel) 0 = .ok (gdtAddress sel) := by
    rw [stdAddInt_eq_ok _ _ (by decide)]
    exact congrArg Except.ok (BitVec.add_zero _)
  have low := gdt_low sel within
  have can := (isCanonicalWrtPagingMode_zero_run s (gdtAddress sel) false).trans
    (hc.machine.canonical_low _ 1 (by decide) (by omega) false)
  unfold Calculate_And_Check_Descriptor_Linear_Address
  spec_bind_with (liftM_run_of_ok global s)
  spec_bind_with (get_run s)
  spec_bind_with read
  spec_bind_with (liftM_run_of_ok global s)
  spec_bind_with (get_run s)
  spec_bind_with (show (pure s.GDTR.base : Walk.Action Addr).run s = (.ok 0x1200000,s)
    from by rw [h.gdtr]; rfl)
  spec_bind_with (liftM_run_of_ok add s)
  spec_bind_with (liftM_run_of_ok zero s)
  spec_bind_with (zeroExtend_full_run s _)
  spec_bind_with (liftM_run_of_ok global s)
  spec_bind_with (get_run s)
  spec_bind_with (show (pure (X86.Runtime.Unsigned s.GDTR.limit) : Walk.Action Int).run s =
    (.ok 63,s) from by rw [h.gdtr]; rfl)
  have allowed : ¬ ((descriptorOffset sel : Int) + 0 + 8 - 1 > 63) := by omega
  simp only [descriptorOffset,X86.Runtime.Unsigned] at allowed ⊢
  simp only [Bool.false_eq_true,↓reduceIte,allowed,decide_false]
  spec_bind_with (canonical_check hc _ 0 can)
  rfl

def loaded (seg : Segment) (sel : Segment_Selector) (v : Addr) : Segment :=
  { seg with
    selector := sel, descriptor := X86.Runtime.InitializedBits.ofValue v,
    descriptor_high := X86.Runtime.InitializedBits.ofValue 0, descriptor_valid := some true }

theorem Tables.load (h : Tables s) (hc : EntryCore inst s) (sel : Segment_Selector) (seg : Segment)
    (nonnull : Is_Null_Segment_Selector sel = .ok false)
    (global : Is_Local_Segment_Selector sel = .ok false)
    (within : descriptorOffset sel + 8 ≤ 64)
    (word : WordAt s.external.ram (gdtAddress sel) v) :
    (Load_Segment_Descriptor sel seg false).run s =
      (.ok (loaded seg sel v),DescriptorRead.afterLinear s) := by
  unfold Load_Segment_Descriptor
  spec_bind_with (liftM_run_of_ok nonnull s)
  spec_bind_with (h.gdt_address hc sel global within)
  spec_bind_with (linear hc word (gdt_low sel within))
  rfl

theorem Tables.cs (h : Tables s) (hc : EntryCore inst s) :
    (Load_Segment_Descriptor 8 s.CS false).run s =
      (.ok kcs,DescriptorRead.afterLinear s) := by
  rw [hc.cs]
  exact h.load hc 8 kcs rfl rfl (by decide) h.installed.cs

theorem Tables.ss (h : Tables s) (hc : EntryCore inst s) (ss : s.SS = kss) :
    (Load_Segment_Descriptor 0x10 s.SS false).run s =
      (.ok kss,DescriptorRead.afterLinear s) := by
  rw [ss]
  exact h.load hc 0x10 kss rfl rfl (by decide) h.installed.ss

end Kernel.Proofs.Direct.DescriptorRead
