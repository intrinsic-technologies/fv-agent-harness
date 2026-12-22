import Harness.Proofs.IrqCsChoices

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.Low.Irq.CsRefresh
open X86 X86.Machine X86.Runtime X86.Helpers Kernel.Spec.Platform Kernel.Spec.Layout
open scoped X86.Machine.Hardware

section
variable {ε : Type} {m : Type → Type} [Monad m] [MonadExcept (Runtime.Error ε) m]

theorem sliceEq (x k : BitVec 64) (start width : Int)
    (mask : (BitSlice.get k start width == (0 : Bits width)) =
      (BitSlice.get (0 : Bits 64) start width == (0 : Bits width))) :
    (InitializedBits.readSlice (size := 64) ⟨x, k⟩ start width : m _) =
      InitializedBits.readSlice (size := 64) ⟨x, 0⟩ start width := by
  unfold InitializedBits.readSlice
  change (if BitSlice.get k start width == (0 : Bits width) then pure (BitSlice.get x start width)
    else throw (.uninitializedRead : Runtime.Error ε)) = _
  rw [mask]

theorem slice44_1 (x : BitVec 64) :
    (InitializedBits.readSlice (size := 64) ⟨x, 0x0010000000000000#64⟩ 44 1 : m _) =
      InitializedBits.readSlice (size := 64) ⟨x, 0⟩ 44 1 :=
  sliceEq _ _ _ _ (by decide)

theorem slice43_1 (x : BitVec 64) :
    (InitializedBits.readSlice (size := 64) ⟨x, 0x0010000000000000#64⟩ 43 1 : m _) =
      InitializedBits.readSlice (size := 64) ⟨x, 0⟩ 43 1 :=
  sliceEq _ _ _ _ (by decide)

theorem slice53_1 (x : BitVec 64) :
    (InitializedBits.readSlice (size := 64) ⟨x, 0x0010000000000000#64⟩ 53 1 : m _) =
      InitializedBits.readSlice (size := 64) ⟨x, 0⟩ 53 1 :=
  sliceEq _ _ _ _ (by decide)

theorem slice54_1 (x : BitVec 64) :
    (InitializedBits.readSlice (size := 64) ⟨x, 0x0010000000000000#64⟩ 54 1 : m _) =
      InitializedBits.readSlice (size := 64) ⟨x, 0⟩ 54 1 :=
  sliceEq _ _ _ _ (by decide)

theorem slice0_32 (x : BitVec 64) :
    (InitializedBits.readSlice (size := 64) ⟨x, 0xffffffff00000000#64⟩ 0 32 : m _) =
      InitializedBits.readSlice (size := 64) ⟨x, 0⟩ 0 32 :=
  sliceEq _ _ _ _ (by decide)

theorem slice16_16 (x : BitVec 64) :
    (InitializedBits.readSlice (size := 64) ⟨x, 0x0010000000000000#64⟩ 16 16 : m _) =
      InitializedBits.readSlice (size := 64) ⟨x, 0⟩ 16 16 :=
  sliceEq _ _ _ _ (by decide)

theorem slice32_8 (x : BitVec 64) :
    (InitializedBits.readSlice (size := 64) ⟨x, 0x0010000000000000#64⟩ 32 8 : m _) =
      InitializedBits.readSlice (size := 64) ⟨x, 0⟩ 32 8 :=
  sliceEq _ _ _ _ (by decide)

theorem slice56_8 (x : BitVec 64) :
    (InitializedBits.readSlice (size := 64) ⟨x, 0x0010000000000000#64⟩ 56 8 : m _) =
      InitializedBits.readSlice (size := 64) ⟨x, 0⟩ 56 8 :=
  sliceEq _ _ _ _ (by decide)

theorem slice48_4 (x : BitVec 64) :
    (InitializedBits.readSlice (size := 64) ⟨x, 0x0010000000000000#64⟩ 48 4 : m _) =
      InitializedBits.readSlice (size := 64) ⟨x, 0⟩ 48 4 :=
  sliceEq _ _ _ _ (by decide)

theorem slice0_16 (x : BitVec 64) :
    (InitializedBits.readSlice (size := 64) ⟨x, 0x0010000000000000#64⟩ 0 16 : m _) =
      InitializedBits.readSlice (size := 64) ⟨x, 0⟩ 0 16 :=
  sliceEq _ _ _ _ (by decide)

theorem slice55_1 (x : BitVec 64) :
    (InitializedBits.readSlice (size := 64) ⟨x, 0x0010000000000000#64⟩ 55 1 : m _) =
      InitializedBits.readSlice (size := 64) ⟨x, 0⟩ 55 1 :=
  sliceEq _ _ _ _ (by decide)

theorem slice40_4 (x : BitVec 64) :
    (InitializedBits.readSlice (size := 64) ⟨x, 0x0010000000000000#64⟩ 40 4 : m _) =
      InitializedBits.readSlice (size := 64) ⟨x, 0⟩ 40 4 :=
  sliceEq _ _ _ _ (by decide)

theorem slice42_1 (x : BitVec 64) :
    (InitializedBits.readSlice (size := 64) ⟨x, 0x0010000000000000#64⟩ 42 1 : m _) =
      InitializedBits.readSlice (size := 64) ⟨x, 0⟩ 42 1 :=
  sliceEq _ _ _ _ (by decide)

theorem slice40_1 (x : BitVec 64) :
    (InitializedBits.readSlice (size := 64) ⟨x, 0x0010000000000000#64⟩ 40 1 : m _) =
      InitializedBits.readSlice (size := 64) ⟨x, 0⟩ 40 1 :=
  sliceEq _ _ _ _ (by decide)

theorem slice45_2 (x : BitVec 64) :
    (InitializedBits.readSlice (size := 64) ⟨x, 0x0010000000000000#64⟩ 45 2 : m _) =
      InitializedBits.readSlice (size := 64) ⟨x, 0⟩ 45 2 :=
  sliceEq _ _ _ _ (by decide)

theorem slice47_1 (x : BitVec 64) :
    (InitializedBits.readSlice (size := 64) ⟨x, 0x0010000000000000#64⟩ 47 1 : m _) =
      InitializedBits.readSlice (size := 64) ⟨x, 0⟩ 47 1 :=
  sliceEq _ _ _ _ (by decide)

end

variable (s : ICpu) (a : Bool) (lo hi : BitVec 64)

theorem modeRead :
    Is_64Bit_Code_Segment (σ := Kernel.Spec.Uart.Bus) (masked s a lo hi).CS =
      Is_64Bit_Code_Segment (filled s lo hi).CS := by
  cases a with
  | false => rfl
  | true =>
    change Is_64Bit_Code_Segment.source (σ := Kernel.Spec.Uart.Bus) _ = Is_64Bit_Code_Segment.source _
    simp only [Is_64Bit_Code_Segment.source, filled, initializedCs, initialized64,
      InitializedBits.ofValue, cached, masked, ↓reduceIte,
      Is_Code_Segment, Segment_Descriptor.S.partial, Segment_Descriptor.Code.partial,
      Segment_Descriptor.L.partial, Segment_Descriptor.D.partial, slice44_1, slice43_1,
      slice53_1, slice54_1]

section
variable {ε : Type} {m : Type → Type} [Monad m] [MonadExcept (Runtime.Error ε) m]

theorem DRead :
    (Segment_Descriptor.D.partial (masked s a lo hi).CS.descriptor : m _) =
      Segment_Descriptor.D.partial (filled s lo hi).CS.descriptor := by
  cases a with
  | false => rfl
  | true =>
    simp only [Segment_Descriptor.D.partial, masked, filled, cached, initializedCs,
      initialized64, InitializedBits.ofValue, ↓reduceIte, slice54_1]

theorem LRead :
    (Segment_Descriptor.L.partial (masked s a lo hi).CS.descriptor : m _) =
      Segment_Descriptor.L.partial (filled s lo hi).CS.descriptor := by
  cases a with
  | false => rfl
  | true =>
    simp only [Segment_Descriptor.L.partial, masked, filled, cached, initializedCs,
      initialized64, InitializedBits.ofValue, ↓reduceIte, slice53_1]

theorem SRead :
    (Segment_Descriptor.S.partial (masked s a lo hi).CS.descriptor : m _) =
      Segment_Descriptor.S.partial (filled s lo hi).CS.descriptor := by
  cases a with
  | false => rfl
  | true =>
    simp only [Segment_Descriptor.S.partial, masked, filled, cached, initializedCs,
      initialized64, InitializedBits.ofValue, ↓reduceIte, slice44_1]

theorem PRead :
    (Segment_Descriptor.P.partial (masked s a lo hi).CS.descriptor : m _) =
      Segment_Descriptor.P.partial (filled s lo hi).CS.descriptor := by
  cases a with
  | false => rfl
  | true =>
    simp only [Segment_Descriptor.P.partial, masked, filled, cached, initializedCs,
      initialized64, InitializedBits.ofValue, ↓reduceIte, slice47_1]

theorem ARead :
    (Segment_Descriptor.A.partial (masked s a lo hi).CS.descriptor : m _) =
      Segment_Descriptor.A.partial (filled s lo hi).CS.descriptor := by
  cases a with
  | false => rfl
  | true =>
    simp only [Segment_Descriptor.A.partial, masked, filled, cached, initializedCs,
      initialized64, InitializedBits.ofValue, ↓reduceIte, slice40_1]

theorem GRead :
    (Segment_Descriptor.G.partial (masked s a lo hi).CS.descriptor : m _) =
      Segment_Descriptor.G.partial (filled s lo hi).CS.descriptor := by
  cases a with
  | false => rfl
  | true =>
    simp only [Segment_Descriptor.G.partial, masked, filled, cached, initializedCs,
      initialized64, InitializedBits.ofValue, ↓reduceIte, slice55_1]

theorem ConformingRead :
    (Segment_Descriptor.Conforming.partial (masked s a lo hi).CS.descriptor : m _) =
      Segment_Descriptor.Conforming.partial (filled s lo hi).CS.descriptor := by
  cases a with
  | false => rfl
  | true =>
    simp only [Segment_Descriptor.Conforming.partial, masked, filled, cached, initializedCs,
      initialized64, InitializedBits.ofValue, ↓reduceIte, slice42_1]

theorem CodeRead :
    (Segment_Descriptor.Code.partial (masked s a lo hi).CS.descriptor : m _) =
      Segment_Descriptor.Code.partial (filled s lo hi).CS.descriptor := by
  cases a with
  | false => rfl
  | true =>
    simp only [Segment_Descriptor.Code.partial, masked, filled, cached, initializedCs,
      initialized64, InitializedBits.ofValue, ↓reduceIte, slice43_1]

theorem DPLRead :
    (Segment_Descriptor.DPL.partial (masked s a lo hi).CS.descriptor : m _) =
      Segment_Descriptor.DPL.partial (filled s lo hi).CS.descriptor := by
  cases a with
  | false => rfl
  | true =>
    simp only [Segment_Descriptor.DPL.partial, masked, filled, cached, initializedCs,
      initialized64, InitializedBits.ofValue, ↓reduceIte, slice45_2]

theorem typeRead :
    (Segment_Descriptor.«Type».partial (masked s a lo hi).CS.descriptor : m _) =
      Segment_Descriptor.«Type».partial (filled s lo hi).CS.descriptor := by
  cases a with
  | false => rfl
  | true =>
    simp only [Segment_Descriptor.«Type».partial, masked, filled, cached, initializedCs,
      initialized64, InitializedBits.ofValue, ↓reduceIte, slice40_4]

end

theorem baseRead :
    Get_Segment_Base (masked s a lo hi).CS = Get_Segment_Base (filled s lo hi).CS := by
  cases a
  · simp only [Get_Segment_Base, Descriptor_High.Base_High.partial, masked,
      filled, cached, initializedCs, initialized64, InitializedBits.ofValue, slice0_32]
    rfl
  · simp only [Get_Segment_Base, Descriptor_High.Base_High.partial,
      Segment_Descriptor.Base.partial, masked, filled, cached, initializedCs, initialized64,
      InitializedBits.ofValue, ↓reduceIte, slice0_32, slice56_8, slice32_8, slice16_16]

theorem limitRead :
    Get_Segment_Limit (masked s a lo hi).CS = Get_Segment_Limit (filled s lo hi).CS := by
  cases a with
  | false => rfl
  | true =>
    simp only [Get_Segment_Limit, Segment_Descriptor.Limit.partial,
      Segment_Descriptor.G.partial, masked, filled, cached, initializedCs, initialized64,
      InitializedBits.ofValue, ↓reduceIte, slice48_4, slice0_16, slice55_1]

theorem systemRead :
    Is_System_Segment (masked s a lo hi).CS = Is_System_Segment (filled s lo hi).CS := by
  unfold Is_System_Segment
  rw [SRead]
  rfl

theorem linearCodeRead (c : Segment) (ip : BitVec 64) :
    Compute_Linear_Address (σ := Kernel.Spec.Uart.Bus) c ip (masked s a lo hi).CS =
      Compute_Linear_Address c ip (filled s lo hi).CS := by
  unfold Compute_Linear_Address
  rw [modeRead]

theorem linearSelfRead (ip : BitVec 64) :
    Compute_Linear_Address (σ := Kernel.Spec.Uart.Bus) (masked s a lo hi).CS ip (masked s a lo hi).CS =
      Compute_Linear_Address (filled s lo hi).CS ip (filled s lo hi).CS := by
  unfold Compute_Linear_Address
  simp only [modeRead, systemRead, baseRead]
  rfl

variable [Get_CPUID_Value.Binding Kernel.Spec.Uart.Bus] [X86.Config.Value.Feature_4G_Limit_Treated_As_Flat_Segment]

theorem translateRead (logical : Address_Translation) (alignment : Memory_Alignment_Type)
    (fetch : Bool) :
    Translate_Logical_To_Linear (σ := Kernel.Spec.Uart.Bus) logical alignment (masked s a lo hi).CS fetch =
      Translate_Logical_To_Linear logical alignment (filled s lo hi).CS fetch := by
  unfold Translate_Logical_To_Linear
  simp only [linearCodeRead, modeRead]

end JobChannel.HTTPS.Agent.Low.Irq.CsRefresh
