import Harness.Proofs.IrqCsBindings

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.Low.Irq.CsRefresh

open X86 X86.Machine X86.Helpers X86.Runtime Kernel.Spec.Platform Kernel.Spec.Layout
open scoped X86.Machine.Hardware

variable (L : LayoutConfig) (sb : StaticPlatformBindings) (tsc : BitVec 64)

theorem Checked.X86.Helpers.Select_FXSAVE_Fields
    (valid : IrqBindings L sb) (wide : Bool) (linear_address : Bits 64) :
    letI := mkStepBindings sb tsc
    Stable (Select_FXSAVE_Fields wide linear_address) := by
  letI := mkStepBindings sb tsc
  have fixed : @StaticPlatformBindings.fxsave sb = (fun {σ} => canonicalFxsaveBindings (σ := σ)) :=
    funext fun σ => valid.1.2.2.2.2.2.2.2.1 (σ := σ)
  cases sb
  dsimp only at fixed
  subst fixed
  unfold Select_FXSAVE_Fields
  exact Stable.inspect (fun _ _ _ _ => rfl) (fun _ => Stable.widen (Stable.resultSameEmpty _))

theorem Checked.X86.Helpers.Select_FXSAVE_AC
    (valid : IrqBindings L sb) (wide : Bool) (linear_address : Bits 64) :
    letI := mkStepBindings sb tsc
    Stable (Select_FXSAVE_AC wide linear_address) := by
  letI := mkStepBindings sb tsc
  have fixed : @StaticPlatformBindings.fxsave sb = (fun {σ} => canonicalFxsaveBindings (σ := σ)) :=
    funext fun σ => valid.1.2.2.2.2.2.2.2.1 (σ := σ)
  cases sb
  dsimp only at fixed
  subst fixed
  unfold Select_FXSAVE_AC
  exact Stable.inspect (fun _ _ _ _ => rfl) (fun _ => Stable.widen (Stable.resultSameEmpty _))

theorem Checked.X86.Helpers.Select_FXSAVE_Page_Fault_Priority
    (valid : IrqBindings L sb) (wide : Bool) (linear_address : Bits 64) (fault_vector : Int) :
    letI := mkStepBindings sb tsc
    Stable (Select_FXSAVE_Page_Fault_Priority wide linear_address fault_vector) := by
  letI := mkStepBindings sb tsc
  have fixed : @StaticPlatformBindings.fxsave sb = (fun {σ} => canonicalFxsaveBindings (σ := σ)) :=
    funext fun σ => valid.1.2.2.2.2.2.2.2.1 (σ := σ)
  cases sb
  dsimp only at fixed
  subst fixed
  unfold Select_FXSAVE_Page_Fault_Priority
  exact Stable.inspect (fun _ _ _ _ => rfl) (fun _ => Stable.widen (Stable.resultSameEmpty _))

theorem Checked.X86.Helpers.Select_FXSAVE_Reserved_Header
    (valid : IrqBindings L sb) (wide : Bool) (linear_address : Bits 64) :
    letI := mkStepBindings sb tsc
    Stable (Select_FXSAVE_Reserved_Header wide linear_address) := by
  letI := mkStepBindings sb tsc
  have fixed : @StaticPlatformBindings.fxsave sb = (fun {σ} => canonicalFxsaveBindings (σ := σ)) :=
    funext fun σ => valid.1.2.2.2.2.2.2.2.1 (σ := σ)
  cases sb
  dsimp only at fixed
  subst fixed
  unfold Select_FXSAVE_Reserved_Header
  exact Stable.inspect (fun _ _ _ _ => rfl) (fun _ => Stable.widen (Stable.resultSameEmpty _))

theorem Checked.X86.Helpers.Select_FXSAVE_Reserved_Slot
    (valid : IrqBindings L sb) (wide : Bool) (linear_address : Bits 64) (slot : Bits 3) :
    letI := mkStepBindings sb tsc
    Stable (Select_FXSAVE_Reserved_Slot wide linear_address slot) := by
  letI := mkStepBindings sb tsc
  have fixed : @StaticPlatformBindings.fxsave sb = (fun {σ} => canonicalFxsaveBindings (σ := σ)) :=
    funext fun σ => valid.1.2.2.2.2.2.2.2.1 (σ := σ)
  cases sb
  dsimp only at fixed
  subst fixed
  unfold Select_FXSAVE_Reserved_Slot
  exact Stable.inspect (fun _ _ _ _ => rfl) (fun _ => Stable.widen (Stable.resultSameEmpty _))

theorem Checked.X86.Helpers.Select_FXSAVE_Schedule_Domain
    (valid : IrqBindings L sb) (wide : Bool) (linear_address : Bits 64) :
    letI := mkStepBindings sb tsc
    Stable (Select_FXSAVE_Schedule_Domain wide linear_address) := by
  letI := mkStepBindings sb tsc
  have fixed : @StaticPlatformBindings.fxsave sb = (fun {σ} => canonicalFxsaveBindings (σ := σ)) :=
    funext fun σ => valid.1.2.2.2.2.2.2.2.1 (σ := σ)
  cases sb
  dsimp only at fixed
  subst fixed
  unfold Select_FXSAVE_Schedule_Domain
  exact Stable.inspect (fun _ _ _ _ => rfl) (fun _ => Stable.widen (Stable.resultSameEmpty _))

theorem Checked.X86.Helpers.Select_FXSAVE_Write_Swap
    (valid : IrqBindings L sb) (wide : Bool) (linear_address : Bits 64) (first second : FXSAVE_Write_Request) :
    letI := mkStepBindings sb tsc
    Stable (Select_FXSAVE_Write_Swap wide linear_address first second) := by
  letI := mkStepBindings sb tsc
  have fixed : @StaticPlatformBindings.fxsave sb = (fun {σ} => canonicalFxsaveBindings (σ := σ)) :=
    funext fun σ => valid.1.2.2.2.2.2.2.2.1 (σ := σ)
  cases sb
  dsimp only at fixed
  subst fixed
  unfold Select_FXSAVE_Write_Swap
  exact Stable.inspect (fun _ _ _ _ => rfl) (fun _ => Stable.widen (Stable.resultSameEmpty _))

theorem Checked.X86.Helpers.Select_Buffered_Stack_Return_Swap
    (valid : IrqBindings L sb) (group : Buffered_Stack_Return_Group) (operand_size : Int) (first second : Stack_Return_Read_Request) :
    letI := mkStepBindings sb tsc
    Stable (Select_Buffered_Stack_Return_Swap group operand_size first second) := by
  letI := mkStepBindings sb tsc
  have fixed : @StaticPlatformBindings.stackReturn sb = (fun {σ} => Bindings.StackReturn.fixed false false (σ := σ)) :=
    funext fun σ => valid.1.2.2.2.2.2.2.2.2.1 (σ := σ)
  cases sb
  dsimp only at fixed
  subst fixed
  unfold Select_Buffered_Stack_Return_Swap
  refine Stable.bind (Stable.check _) (fun _ => ?_)
  refine Stable.bind (Stable.check _) (fun _ => ?_)
  refine Stable.bind (Stable.check _) (fun _ => ?_)
  exact Stable.inspect (fun _ _ _ _ => rfl) (fun _ => Stable.widen (Stable.resultSameEmpty _))

theorem Checked.X86.Helpers.Select_Stack_Return_Validation_Fault
    (valid : IrqBindings L sb) (group : Buffered_Stack_Return_Group) (reason : Stack_Return_Validation_Reason) (known_value : Bits 64) (read_fault validation_fault : Exception_Info) :
    letI := mkStepBindings sb tsc
    Stable (Select_Stack_Return_Validation_Fault group reason known_value read_fault validation_fault) := by
  letI := mkStepBindings sb tsc
  have fixed : @StaticPlatformBindings.stackReturn sb = (fun {σ} => Bindings.StackReturn.fixed false false (σ := σ)) :=
    funext fun σ => valid.1.2.2.2.2.2.2.2.2.1 (σ := σ)
  cases sb
  dsimp only at fixed
  subst fixed
  unfold Select_Stack_Return_Validation_Fault
  refine Stable.bind (Stable.check _) (fun _ => ?_)
  refine Stable.bind (Stable.check _) (fun _ => ?_)
  exact Stable.inspect (fun _ _ _ _ => rfl) (fun _ => Stable.widen (Stable.resultSameEmpty _))

theorem Checked.X86.Helpers.Select_Compare_Memory_Order
    (valid : IrqBindings L sb) (operand_size : Int) (source_segment : Segment) (source : Bits 64) (destination_segment : Segment) (destination : Bits 64) :
    letI := mkStepBindings sb tsc
    Stable (Select_Compare_Memory_Order operand_size source_segment source destination_segment destination) := by
  letI := mkStepBindings sb tsc
  have fixed : @StaticPlatformBindings.compareMemory sb = (fun {σ} => Bindings.CompareMemory.fixed false false false (σ := σ)) :=
    funext fun σ => valid.1.2.2.2.2.2.2.2.2.2.1 (σ := σ)
  cases sb
  dsimp only at fixed
  subst fixed
  unfold Select_Compare_Memory_Order
  refine Stable.bind (Stable.check _) (fun _ => ?_)
  exact Stable.inspect (fun _ _ _ _ => rfl) (fun _ => Stable.widen (Stable.resultSameEmpty _))

theorem Checked.X86.Helpers.Select_Compare_Memory_Probe
    (valid : IrqBindings L sb) (operand_size : Int) (first_fault : Exception_Info) (second_segment : Segment) (second : Bits 64) :
    letI := mkStepBindings sb tsc
    Stable (Select_Compare_Memory_Probe operand_size first_fault second_segment second) := by
  letI := mkStepBindings sb tsc
  have fixed : @StaticPlatformBindings.compareMemory sb = (fun {σ} => Bindings.CompareMemory.fixed false false false (σ := σ)) :=
    funext fun σ => valid.1.2.2.2.2.2.2.2.2.2.1 (σ := σ)
  cases sb
  dsimp only at fixed
  subst fixed
  unfold Select_Compare_Memory_Probe
  refine Stable.bind (Stable.check _) (fun _ => ?_)
  refine Stable.bind (Stable.check _) (fun _ => ?_)
  exact Stable.inspect (fun _ _ _ _ => rfl) (fun _ => Stable.widen (Stable.resultSameEmpty _))

theorem Checked.X86.Helpers.Select_Compare_Memory_Fault
    (valid : IrqBindings L sb) (first_fault second_fault : Exception_Info) :
    letI := mkStepBindings sb tsc
    Stable (Select_Compare_Memory_Fault first_fault second_fault) := by
  letI := mkStepBindings sb tsc
  have fixed : @StaticPlatformBindings.compareMemory sb = (fun {σ} => Bindings.CompareMemory.fixed false false false (σ := σ)) :=
    funext fun σ => valid.1.2.2.2.2.2.2.2.2.2.1 (σ := σ)
  cases sb
  dsimp only at fixed
  subst fixed
  unfold Select_Compare_Memory_Fault
  refine Stable.bind (Stable.check _) (fun _ => ?_)
  refine Stable.bind (Stable.check _) (fun _ => ?_)
  exact Stable.inspect (fun _ _ _ _ => rfl) (fun _ => Stable.widen (Stable.resultSameEmpty _))

theorem Checked.X86.Helpers.Select_FP87_Remainder_Reduction
    (valid : IrqBindings L sb) (x y : F80_Type) (nearest : Bool) :
    letI := mkStepBindings sb tsc
    Stable (Select_FP87_Remainder_Reduction x y nearest) := by
  letI := mkStepBindings sb tsc
  have fixed : @StaticPlatformBindings.remainderReduction sb = (fun {σ} => Bindings.RemainderReduction.fixed 0 (σ := σ)) :=
    funext fun σ => valid.1.2.2.2.2.2.2.2.2.2.2.1 (σ := σ)
  cases sb
  dsimp only at fixed
  subst fixed
  unfold Select_FP87_Remainder_Reduction
  exact Stable.inspect (fun _ _ _ _ => rfl) (fun _ => Stable.widen (Stable.resultSameEmpty _))

theorem Checked.X86.Helpers.Get_Cache_Disabled_Memory_Type
    (valid : IrqBindings L sb) (inputs : Memory_Type_Inputs) (address : Bits 64) (pat_pcd_pwt : Bits 3) :
    letI := mkStepBindings sb tsc
    Stable (Get_Cache_Disabled_Memory_Type inputs address pat_pcd_pwt) := by
  letI := mkStepBindings sb tsc
  have fixed := valid.1.2.2.2.2.2.2.1
  cases sb
  dsimp only at fixed
  subst fixed
  unfold Get_Cache_Disabled_Memory_Type
  exact Stable.inspect (fun _ _ _ _ => rfl) (fun _ => Stable.resultSameEmpty _)

theorem Checked.X86.Helpers.Emulate_RCPSS
    (valid : IrqBindings L sb) (x : Bits 32) :
    letI := mkStepBindings sb tsc
    Stable (Emulate_RCPSS x) := by
  letI := mkStepBindings sb tsc
  obtain ⟨answer, read⟩ := valid.2.1 x
  unfold _root_.X86.Helpers.Emulate_RCPSS
  refine Stable.inspect ?_ (fun _ => Stable.widen (Stable.resultSameEmpty _))
  intro s a lo hi
  have eq : Emulate_RCPSS.Binding.call x (filled s lo hi) = Emulate_RCPSS.Binding.call x (masked s a lo hi) :=
    (read (filled s lo hi)).trans (read (masked s a lo hi)).symm
  dsimp only
  rw [eq]

theorem Checked.X86.Helpers.Emulate_RSQRTSS
    (valid : IrqBindings L sb) (x : Bits 32) :
    letI := mkStepBindings sb tsc
    Stable (Emulate_RSQRTSS x) := by
  letI := mkStepBindings sb tsc
  obtain ⟨answer, read⟩ := valid.2.2.1 x
  unfold _root_.X86.Helpers.Emulate_RSQRTSS
  refine Stable.inspect ?_ (fun _ => Stable.widen (Stable.resultSameEmpty _))
  intro s a lo hi
  have eq : Emulate_RSQRTSS.Binding.call x (filled s lo hi) = Emulate_RSQRTSS.Binding.call x (masked s a lo hi) :=
    (read (filled s lo hi)).trans (read (masked s a lo hi)).symm
  dsimp only
  rw [eq]

theorem Checked.X86.Helpers.Emulate_F2XM1
    (valid : IrqBindings L sb) (x : F80_Type) :
    letI := mkStepBindings sb tsc
    PartialStable (Emulate_F2XM1 x) := by
  letI := mkStepBindings sb tsc
  obtain ⟨answer, read⟩ := valid.2.2.2.1 x
  unfold _root_.X86.Helpers.Emulate_F2XM1
  refine PartialStable.inspect ?_ (fun _ => PartialStable.widen (PartialStable.result _))
  intro s a lo hi
  have eq : Emulate_F2XM1.Binding.call x (filled s lo hi) = Emulate_F2XM1.Binding.call x (masked s a lo hi) :=
    (read (filled s lo hi)).trans (read (masked s a lo hi)).symm
  dsimp only
  rw [eq]

theorem Checked.X86.Helpers.Emulate_FSIN
    (valid : IrqBindings L sb) (x : F80_Type) :
    letI := mkStepBindings sb tsc
    PartialStable (Emulate_FSIN x) := by
  letI := mkStepBindings sb tsc
  obtain ⟨answer, read⟩ := valid.2.2.2.2.1 x
  unfold _root_.X86.Helpers.Emulate_FSIN
  refine PartialStable.inspect ?_ (fun _ => PartialStable.widen (PartialStable.result _))
  intro s a lo hi
  have eq : Emulate_FSIN.Binding.call x (filled s lo hi) = Emulate_FSIN.Binding.call x (masked s a lo hi) :=
    (read (filled s lo hi)).trans (read (masked s a lo hi)).symm
  dsimp only
  rw [eq]

theorem Checked.X86.Helpers.Emulate_FCOS
    (valid : IrqBindings L sb) (x : F80_Type) :
    letI := mkStepBindings sb tsc
    PartialStable (Emulate_FCOS x) := by
  letI := mkStepBindings sb tsc
  obtain ⟨answer, read⟩ := valid.2.2.2.2.2.1 x
  unfold _root_.X86.Helpers.Emulate_FCOS
  refine PartialStable.inspect ?_ (fun _ => PartialStable.widen (PartialStable.result _))
  intro s a lo hi
  have eq : Emulate_FCOS.Binding.call x (filled s lo hi) = Emulate_FCOS.Binding.call x (masked s a lo hi) :=
    (read (filled s lo hi)).trans (read (masked s a lo hi)).symm
  dsimp only
  rw [eq]

theorem Checked.X86.Helpers.Emulate_FSINCOS
    (valid : IrqBindings L sb) (x : F80_Type) :
    letI := mkStepBindings sb tsc
    PartialStable (Emulate_FSINCOS x) := by
  letI := mkStepBindings sb tsc
  obtain ⟨answer, read⟩ := valid.2.2.2.2.2.2.1 x
  unfold _root_.X86.Helpers.Emulate_FSINCOS
  refine PartialStable.inspect ?_ (fun _ => PartialStable.widen (PartialStable.result _))
  intro s a lo hi
  have eq : Emulate_FSINCOS.Binding.call x (filled s lo hi) = Emulate_FSINCOS.Binding.call x (masked s a lo hi) :=
    (read (filled s lo hi)).trans (read (masked s a lo hi)).symm
  dsimp only
  rw [eq]

theorem Checked.X86.Helpers.Emulate_FPTAN
    (valid : IrqBindings L sb) (x : F80_Type) :
    letI := mkStepBindings sb tsc
    PartialStable (Emulate_FPTAN x) := by
  letI := mkStepBindings sb tsc
  obtain ⟨answer, read⟩ := valid.2.2.2.2.2.2.2.1 x
  unfold _root_.X86.Helpers.Emulate_FPTAN
  refine PartialStable.inspect ?_ (fun _ => PartialStable.widen (PartialStable.result _))
  intro s a lo hi
  have eq : Emulate_FPTAN.Binding.call x (filled s lo hi) = Emulate_FPTAN.Binding.call x (masked s a lo hi) :=
    (read (filled s lo hi)).trans (read (masked s a lo hi)).symm
  dsimp only
  rw [eq]

theorem Checked.X86.Helpers.Emulate_FPATAN
    (valid : IrqBindings L sb) (x y : F80_Type) :
    letI := mkStepBindings sb tsc
    PartialStable (Emulate_FPATAN x y) := by
  letI := mkStepBindings sb tsc
  obtain ⟨answer, read⟩ := valid.2.2.2.2.2.2.2.2.1 x y
  unfold _root_.X86.Helpers.Emulate_FPATAN
  refine PartialStable.inspect ?_ (fun _ => PartialStable.widen (PartialStable.result _))
  intro s a lo hi
  have eq : Emulate_FPATAN.Binding.call x y (filled s lo hi) = Emulate_FPATAN.Binding.call x y (masked s a lo hi) :=
    (read (filled s lo hi)).trans (read (masked s a lo hi)).symm
  dsimp only
  rw [eq]

theorem Checked.X86.Helpers.Emulate_FYL2X
    (valid : IrqBindings L sb) (x y : F80_Type) :
    letI := mkStepBindings sb tsc
    PartialStable (Emulate_FYL2X x y) := by
  letI := mkStepBindings sb tsc
  obtain ⟨answer, read⟩ := valid.2.2.2.2.2.2.2.2.2.1 x y
  unfold _root_.X86.Helpers.Emulate_FYL2X
  refine PartialStable.inspect ?_ (fun _ => PartialStable.widen (PartialStable.result _))
  intro s a lo hi
  have eq : Emulate_FYL2X.Binding.call x y (filled s lo hi) = Emulate_FYL2X.Binding.call x y (masked s a lo hi) :=
    (read (filled s lo hi)).trans (read (masked s a lo hi)).symm
  dsimp only
  rw [eq]

theorem Checked.X86.Helpers.Emulate_FYL2XP1
    (valid : IrqBindings L sb) (x y : F80_Type) :
    letI := mkStepBindings sb tsc
    PartialStable (Emulate_FYL2XP1 x y) := by
  letI := mkStepBindings sb tsc
  obtain ⟨answer, read⟩ := valid.2.2.2.2.2.2.2.2.2.2 x y
  unfold _root_.X86.Helpers.Emulate_FYL2XP1
  refine PartialStable.inspect ?_ (fun _ => PartialStable.widen (PartialStable.result _))
  intro s a lo hi
  have eq : Emulate_FYL2XP1.Binding.call x y (filled s lo hi) = Emulate_FYL2XP1.Binding.call x y (masked s a lo hi) :=
    (read (filled s lo hi)).trans (read (masked s a lo hi)).symm
  dsimp only
  rw [eq]

end JobChannel.HTTPS.Agent.Low.Irq.CsRefresh
