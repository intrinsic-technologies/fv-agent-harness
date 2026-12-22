import Kernel.Proofs.UserStateAccess

namespace Kernel.Proofs.Direct.UserState
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.PageTable
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

open DescriptorRead

variable [inst : Bindings] {slot : Fin 16} {s : BusCpu} {a v : Addr}

theorem Hardware.canonical_check (h : Hardware inst slot s) (a : Addr) (size : Int)
    (can : (Is_Canonical_Wrt_Paging_Mode a size false).run s = (.ok true,s)) :
    (do if (← In_64Bit_Mode) then pure (not (← Is_Canonical_Wrt_Paging_Mode a size false))
        else pure false : Walk.Action Bool).run s = (.ok false,s) := by
  have mode := in64BitMode_of_flatCode64 h.flat h.machine.lma
  spec_run [In_64Bit_Mode => mode, Is_Canonical_Wrt_Paging_Mode => can]

theorem Hardware.gdt_address (hc : Hardware inst slot s) (sel : Segment_Selector)
    (global : Is_Local_Segment_Selector sel = .ok false)
    (within : descriptorOffset sel + 8 ≤ 64) :
    (Calculate_And_Check_Descriptor_Linear_Address sel false false).run s =
      (.ok (gdtAddress sel),s) := by
  have h := hc.tables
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
  spec_bind_with (hc.canonical_check _ 0 can)
  rfl

theorem Hardware.load (h : Hardware inst slot s) (sel : Segment_Selector) (seg : Segment)
    (nonnull : Is_Null_Segment_Selector sel = .ok false)
    (global : Is_Local_Segment_Selector sel = .ok false)
    (within : descriptorOffset sel + 8 ≤ 64)
    (word : WordAt s.external.ram (gdtAddress sel) v) :
    (Load_Segment_Descriptor sel seg false).run s =
      (.ok (DescriptorRead.loaded seg sel v),DescriptorRead.afterLinear s) := by
  unfold Load_Segment_Descriptor
  spec_bind_with (liftM_run_of_ok nonnull s)
  spec_bind_with (h.gdt_address sel global within)
  spec_bind_with (h.linear word (gdt_low sel within))
  rfl

end Kernel.Proofs.Direct.UserState
