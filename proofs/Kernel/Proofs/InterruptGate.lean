import Kernel.Proofs.DescriptorReadGdt

namespace Kernel.Proofs.Direct.InterruptGate

open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open DescriptorRead
open scoped X86.Machine.Hardware

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

def gate : Segment :=
  { selector := 2
    descriptor := X86.Runtime.InitializedBits.ofValue 0x00208e0200087290
    descriptor_high := X86.Runtime.InitializedBits.ofValue 0
    descriptor_valid := some true
    is_stack := none
    is_code := none
    is_64bit_mode_data_segment := none }

variable {s : BusCpu}

private theorem idtr_get (h : Tables s) :
    (get : Walk.Action BusCpu).run s =
      (.ok { s with IDTR := { base := 0x1201000, limit := 511 } },s) := by
  rw [← h.idtr]
  rfl

variable [inst : Bindings]

private theorem mode (hc : EntryCore inst s) :
    Current_Mode.run s = (.ok .IA32e_Mode,s) :=
  currentMode_run s (Walk.supported hc.machine.cr0).toProtectedModePaging hc.machine.lma

private theorem control_get (hc : EntryCore inst s) :
    (get : Walk.Action BusCpu).run s =
      (.ok { s with CPL := 0, IA32_EFER := { s.IA32_EFER with LMA := 1 } },s) := by
  rw [← hc.priv,← hc.machine.lma]
  rfl

theorem low (hc : EntryCore inst s) (h : Tables s) :
    (Load_Interrupt_Or_Trap_Gate_Descriptor .Non_Maskable_Interrupt 2 2).run s =
      (.ok gate,afterLinear s) := by
  have can := (isCanonicalWrtPagingMode_zero_run s 0x1201020 false).trans
    (hc.machine.canonical_low 0x1201020 1 (by decide) (by decide) false)
  unfold Load_Interrupt_Or_Trap_Gate_Descriptor
  spec_bind_rfl
  spec_bind_with (mode hc)
  spec_bind_with (show (pure 16 : Walk.Action Int).run s = (.ok 16,s) from rfl)
  spec_bind_with (idtr_get h)
  spec_bind_with (liftM_run_of_ok (show Std.Bits.Add_int (n := 64) 0x1201000 32 =
    .ok 0x1201020 from rfl) s)
  spec_bind_with (zeroExtend_full_run s 0x1201020)
  spec_bind_with (idtr_get h)
  spec_bind_with (canonical_check hc _ 0 can)
  spec_bind_with (mode hc)
  spec_bind_with (h.gateLo hc)
  rfl

theorem high (hc : EntryCore inst s) (h : Tables s) :
    (Load_Interrupt_Or_Trap_Gate_Descriptor_High 2 .Non_Maskable_Interrupt 2 true).run s =
      (.ok (0 : Addr),afterLinear s) := by
  have can := (isCanonicalWrtPagingMode_zero_run s 0x1201028 false).trans
    (hc.machine.canonical_low 0x1201028 1 (by decide) (by decide) false)
  unfold Load_Interrupt_Or_Trap_Gate_Descriptor_High
  spec_bind_rfl
  spec_bind_with (mode hc)
  spec_bind_with (show (pure 32 : Walk.Action Int).run s = (.ok 32,s) from rfl)
  spec_bind_with (idtr_get h)
  spec_bind_with (liftM_run_of_ok (show Std.Bits.Add_int (n := 64) 0x1201000 32 =
    .ok 0x1201020 from rfl) s)
  spec_bind_with (liftM_run_of_ok (show Std.Bits.Add_int (n := 64) 0x1201020 8 =
    .ok 0x1201028 from rfl) s)
  spec_bind_with (zeroExtend_full_run s 0x1201028)
  spec_bind_with (idtr_get h)
  spec_bind_with (canonical_check hc _ 0 can)
  exact h.gateHi hc

theorem limit (_hc : EntryCore inst s) (h : Tables s) :
    Is_Segment_Limit_Violation s.TR 0x2c 8 = .ok false := by
  have config : ∃ b, X86.Config.Read.Feature_4G_Limit_Treated_As_Flat_Segment
      (exception := Empty) = .ok b := ⟨_,rfl⟩
  obtain ⟨b,hb⟩ := config
  rw [h.tr]
  unfold Is_Segment_Limit_Violation
  rw [hb]
  cases b <;> rfl

theorem size (hc : EntryCore inst s) : (Get_System_Segment_Size gate).run s = (.ok (64 : Int),s) := by
  unfold Get_System_Segment_Size
  spec_bind_with (show (Segment_Descriptor.S.partial gate.descriptor :
    Walk.Action (BitVec 1)).run s = (.ok 0,s) from rfl)
  spec_bind_rfl
  spec_bind_with (show (Segment_Descriptor.«Type».partial gate.descriptor :
    Walk.Action (BitVec 4)).run s = (.ok 14,s) from rfl)
  spec_bind_with (control_get hc)
  rfl

theorem target (hc : EntryCore inst s) (h : Tables s) :
    (Get_Target_From_Gate gate .Non_Maskable_Interrupt 2).run s =
      (.ok (kcs,(0x207290 : Addr)),afterLinear (afterLinear s)) := by
  have ht := core_afterLinear hc
  have hu := core_afterLinear ht
  have dpl : (Segment_Descriptor.DPL.partial kcs.descriptor : Walk.Action (BitVec 2)).run
      (afterLinear (afterLinear s)) = (.ok 0,afterLinear (afterLinear s)) := rfl
  unfold Get_Target_From_Gate
  spec_bind_rfl
  spec_bind_with (show (Segment_Descriptor.Selector.partial gate.descriptor :
    Walk.Action (BitVec 16)).run s = (.ok 8,s) from rfl)
  spec_bind_with (mode hc)
  spec_bind_with (liftM_run_of_ok (show Get_Segment_Type gate =
    .ok .System_Interrupt_Gate from rfl) s)
  spec_bind_rfl
  spec_bind_with (control_get hc)
  spec_bind_with (show (Segment_Descriptor.P.partial gate.descriptor :
    Walk.Action (BitVec 1)).run s = (.ok 1,s) from rfl)
  spec_bind_with (show (Segment_Descriptor.Offset.partial gate.descriptor :
    Walk.Action (BitVec 32)).run s = (.ok 0x207290,s) from rfl)
  spec_bind_with (show (Std.Bits.Zero_Extend (source_size := 32) 0x207290 64 :
    Walk.Action Addr).run s = (.ok 0x207290,s) from rfl)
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
  spec_bind_with (size hu)
  rfl

end Kernel.Proofs.Direct.InterruptGate
