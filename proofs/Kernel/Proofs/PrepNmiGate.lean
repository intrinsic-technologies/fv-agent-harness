import Kernel.Proofs.PrepNmiControl
import X86.Helpers.Load_Interrupt_Or_Trap_Gate_Descriptor
import X86.Helpers.Get_Target_From_Gate

namespace Kernel.Proofs.Direct.PrepNmi
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.Guarantees
open DescriptorRead (kss ktr)
open scoped X86.Machine.Hardware Kernel.Proofs.Direct.PrepRam X86.Runtime.Syntax

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {early : Bool} {s : Cpu}

def gate (early : Bool) : Segment :=
  { selector := 2
    descriptor := X86.Runtime.InitializedBits.ofValue (gateWord early)
    descriptor_high := X86.Runtime.InitializedBits.ofValue 0
    descriptor_valid := some true
    is_stack := none
    is_code := none
    is_64bit_mode_data_segment := none }

private theorem idtr_get (h : Tables early s) :
    (get : Action Cpu).run s =
      (.ok { s with IDTR := idtr early },s) := by
  rw [← h.idtr]
  rfl

variable [inst : Bindings]

private theorem control_get (hc : PrepRam.Core inst s) :
    (get : Action Cpu).run s =
      (.ok { s with CPL := 0, IA32_EFER := { s.IA32_EFER with LMA := 1 } },s) := by
  rw [← hc.priv,← hc.machine.lma]
  rfl

theorem low_false (hc : PrepRam.Core inst s) (h : Tables false s) :
    (Load_Interrupt_Or_Trap_Gate_Descriptor .Non_Maskable_Interrupt 2 2).run s =
      (.ok (gate false),afterLinear s) := by
  have can := (isCanonicalWrtPagingMode_zero_run s 0x1201020 false).trans
    (hc.machine.canonical_low 0x1201020 1 (by decide) (by decide) false)
  unfold Load_Interrupt_Or_Trap_Gate_Descriptor
  spec_bind_rfl
  spec_bind_with (mode hc)
  spec_bind_with (show (pure 16 : Action Int).run s = (.ok 16,s) from rfl)
  spec_bind_with (idtr_get h)
  spec_bind_with (liftM_run_of_ok (show Std.Bits.Add_int (n := 64) 0x1201000 32 =
    .ok 0x1201020 from rfl) s)
  spec_bind_with (zeroExtend_full_run s 0x1201020)
  spec_bind_with (idtr_get h)
  spec_bind_with (canonical_check hc _ 0 can)
  spec_bind_with (mode hc)
  spec_bind_with (h.gateLo hc)
  rfl

theorem high_false (hc : PrepRam.Core inst s) (h : Tables false s) :
    (Load_Interrupt_Or_Trap_Gate_Descriptor_High 2 .Non_Maskable_Interrupt 2 true).run s =
      (.ok (0 : Addr),afterLinear s) := by
  have can := (isCanonicalWrtPagingMode_zero_run s 0x1201028 false).trans
    (hc.machine.canonical_low 0x1201028 1 (by decide) (by decide) false)
  unfold Load_Interrupt_Or_Trap_Gate_Descriptor_High
  spec_bind_rfl
  spec_bind_with (mode hc)
  spec_bind_with (show (pure 32 : Action Int).run s = (.ok 32,s) from rfl)
  spec_bind_with (idtr_get h)
  spec_bind_with (liftM_run_of_ok (show Std.Bits.Add_int (n := 64) 0x1201000 32 =
    .ok 0x1201020 from rfl) s)
  spec_bind_with (liftM_run_of_ok (show Std.Bits.Add_int (n := 64) 0x1201020 8 =
    .ok 0x1201028 from rfl) s)
  spec_bind_with (zeroExtend_full_run s 0x1201028)
  spec_bind_with (idtr_get h)
  spec_bind_with (canonical_check hc _ 0 can)
  exact h.gateHi hc

theorem low_true (hc : PrepRam.Core inst s) (h : Tables true s) :
    (Load_Interrupt_Or_Trap_Gate_Descriptor .Non_Maskable_Interrupt 2 2).run s =
      (.ok (gate true),afterLinear s) := by
  have can := (isCanonicalWrtPagingMode_zero_run s 0x1220020 false).trans
    (hc.machine.canonical_low 0x1220020 1 (by decide) (by decide) false)
  unfold Load_Interrupt_Or_Trap_Gate_Descriptor
  spec_bind_rfl
  spec_bind_with (mode hc)
  spec_bind_with (show (pure 16 : Action Int).run s = (.ok 16,s) from rfl)
  spec_bind_with (idtr_get h)
  spec_bind_with (liftM_run_of_ok (show Std.Bits.Add_int (n := 64) 0x1220000 32 =
    .ok 0x1220020 from rfl) s)
  spec_bind_with (zeroExtend_full_run s 0x1220020)
  spec_bind_with (idtr_get h)
  spec_bind_with (canonical_check hc _ 0 can)
  spec_bind_with (mode hc)
  spec_bind_with (h.gateLo hc)
  rfl

theorem high_true (hc : PrepRam.Core inst s) (h : Tables true s) :
    (Load_Interrupt_Or_Trap_Gate_Descriptor_High 2 .Non_Maskable_Interrupt 2 true).run s =
      (.ok (0 : Addr),afterLinear s) := by
  have can := (isCanonicalWrtPagingMode_zero_run s 0x1220028 false).trans
    (hc.machine.canonical_low 0x1220028 1 (by decide) (by decide) false)
  unfold Load_Interrupt_Or_Trap_Gate_Descriptor_High
  spec_bind_rfl
  spec_bind_with (mode hc)
  spec_bind_with (show (pure 32 : Action Int).run s = (.ok 32,s) from rfl)
  spec_bind_with (idtr_get h)
  spec_bind_with (liftM_run_of_ok (show Std.Bits.Add_int (n := 64) 0x1220000 32 =
    .ok 0x1220020 from rfl) s)
  spec_bind_with (liftM_run_of_ok (show Std.Bits.Add_int (n := 64) 0x1220020 8 =
    .ok 0x1220028 from rfl) s)
  spec_bind_with (zeroExtend_full_run s 0x1220028)
  spec_bind_with (idtr_get h)
  spec_bind_with (canonical_check hc _ 0 can)
  exact h.gateHi hc

theorem low (hc : PrepRam.Core inst s) (h : Tables early s) :
    (Load_Interrupt_Or_Trap_Gate_Descriptor .Non_Maskable_Interrupt 2 2).run s =
      (.ok (gate early),afterLinear s) := by
  cases early
  · exact low_false hc h
  · exact low_true hc h

theorem high (hc : PrepRam.Core inst s) (h : Tables early s) :
    (Load_Interrupt_Or_Trap_Gate_Descriptor_High 2 .Non_Maskable_Interrupt 2 true).run s =
      (.ok (0 : Addr),afterLinear s) := by
  cases early
  · exact high_false hc h
  · exact high_true hc h

theorem limit (_hc : PrepRam.Core inst s) (h : Tables false s) :
    Is_Segment_Limit_Violation s.TR 0x2c 8 = .ok false := by
  have config : ∃ b, X86.Config.Read.Feature_4G_Limit_Treated_As_Flat_Segment
      (exception := Empty) = .ok b := ⟨_,rfl⟩
  obtain ⟨b,hb⟩ := config
  rw [h.tr rfl]
  unfold Is_Segment_Limit_Violation
  rw [hb]
  cases b <;> rfl

theorem size (early : Bool) (hc : PrepRam.Core inst s) : (Get_System_Segment_Size (gate early)).run s = (.ok (64 : Int),s) := by
  unfold Get_System_Segment_Size
  spec_bind_with (show (Segment_Descriptor.S.partial (gate early).descriptor :
    Action (BitVec 1)).run s = (.ok 0,s) by cases early <;> rfl)
  spec_bind_rfl
  spec_bind_with (show (Segment_Descriptor.«Type».partial (gate early).descriptor :
    Action (BitVec 4)).run s = (.ok 14,s) by cases early <;> rfl)
  spec_bind_with (control_get hc)
  rfl

theorem gate_target (hc : PrepRam.Core inst s) (h : Tables early s) :
    (Get_Target_From_Gate (gate early) .Non_Maskable_Interrupt 2).run s =
      (.ok (kcs,(0x207290 : Addr)),afterLinear (afterLinear s)) := by
  have ht := core_afterLinear hc
  have hu := core_afterLinear ht
  have dpl : (Segment_Descriptor.DPL.partial kcs.descriptor : Action (BitVec 2)).run
      (afterLinear (afterLinear s)) = (.ok 0,afterLinear (afterLinear s)) := rfl
  unfold Get_Target_From_Gate
  spec_bind_rfl
  spec_bind_with (show (Segment_Descriptor.Selector.partial (gate early).descriptor :
    Action (BitVec 16)).run s = (.ok 8,s) by cases early <;> rfl)
  spec_bind_with (mode hc)
  spec_bind_with (liftM_run_of_ok (show Get_Segment_Type (gate early) =
    .ok .System_Interrupt_Gate by cases early <;> rfl) s)
  spec_bind_rfl
  spec_bind_with (control_get hc)
  spec_bind_with (show (Segment_Descriptor.P.partial (gate early).descriptor :
    Action (BitVec 1)).run s = (.ok 1,s) by cases early <;> rfl)
  spec_bind_with (show (Segment_Descriptor.Offset.partial (gate early).descriptor :
    Action (BitVec 32)).run s = (.ok 0x207290,s) by cases early <;> rfl)
  spec_bind_with (show (Std.Bits.Zero_Extend (source_size := 32) 0x207290 64 :
    Action Addr).run s = (.ok 0x207290,s) from rfl)
  spec_bind_with (control_get hc)
  spec_bind_with (high hc h)
  spec_bind_with (liftM_run_of_ok (show Std.Bits.Is_Zero (size := 5) 0 =
    .ok true from rfl) (afterLinear s))
  spec_bind_with (liftM_run_of_ok (show Is_Null_Segment_Selector 8 =
    .ok false from rfl) (afterLinear s))
  spec_bind_with (get_run (afterLinear s))
  spec_bind_with (h.afterLinear.cs ht)
  spec_bind_with (liftM_run_of_ok (show Is_Code_Segment kcs =
    .ok true from rfl) (afterLinear (afterLinear s)))
  spec_bind_with dpl
  spec_bind_with (control_get hu)
  spec_bind_with (control_get hu)
  spec_bind_with (kcs_mode _ hu.machine.lma)
  spec_bind_with dpl
  spec_bind_with (size early hu)
  rfl

end Kernel.Proofs.Direct.PrepNmi
