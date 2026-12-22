import Kernel.Proofs.UserInstrSystemGroupLarDecode

namespace Kernel.Proofs.Direct.UserInstr.Lsl
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Statement
open scoped X86.Machine.Hardware X86.Runtime.Syntax
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

def accepted (t : BusCpu) : BusCpu := {t with RFLAGS := Runtime.setSlice t.RFLAGS 6 1 1}

def lslValue (w : Int) : Runtime.Bits w := BitVec.ofNat w.toNat 0xffffffff

private theorem fromOption {α : Type} {e : Except (Runtime.Error Empty) α} {v : α}
    (h : e.toOption = some v) : e = .ok v := by
  cases e
  · contradiction
  · exact congrArg Except.ok (Option.some.inj h)

theorem limitOf {v : Addr} {L : Int} (h : (Get_Segment_Limit (Lar.bare v)).toOption = some L)
    (seg : Segment) (sel : Segment_Selector) :
    Get_Segment_Limit (DescriptorRead.loaded seg sel v) = .ok L := by
  have e : Get_Segment_Limit (DescriptorRead.loaded seg sel v) = Get_Segment_Limit (Lar.bare v) := rfl
  exact e.trans (fromOption h)

variable [inst : Bindings] {i : Fin 16} {t : BusCpu} {w w' : Int}

theorem highAddress (h : Selector.Source inst i t) {sel : Segment_Selector}
    (global : Is_Local_Segment_Selector sel = .ok false) (hidx : Segment_Selector.Index sel = 6) :
    (Calculate_And_Check_Descriptor_Linear_Address sel true false).run t = (.ok 0x1200038,t) := by
  obtain ⟨valid,hv⟩ := Option.isSome_iff_exists.mp h.hw.tables.ldtr
  have read : (X86.Runtime.readInitialized t.LDTR.descriptor_valid : Walk.Action Bool).run t =
      (.ok valid,t) := by rw [hv]; rfl
  have can := (isCanonicalWrtPagingMode_zero_run t 0x1200038 false).trans
    (h.hw.machine.canonical_low _ 1 (by decide) (by decide) false)
  unfold Calculate_And_Check_Descriptor_Linear_Address
  rw [hidx]
  spec_bind_with (liftM_run_of_ok global t)
  spec_bind_with (get_run t)
  spec_bind_with read
  spec_bind_with (liftM_run_of_ok global t)
  spec_bind_with (get_run t)
  spec_bind_with (show (pure t.GDTR.base : Walk.Action Addr).run t = (.ok 0x1200000,t)
    from by rw [h.hw.tables.gdtr]; rfl)
  spec_bind_rfl
  spec_bind_rfl
  spec_bind_rfl
  spec_bind_with (liftM_run_of_ok global t)
  spec_bind_with (get_run t)
  spec_bind_with (show (pure (X86.Runtime.Unsigned t.GDTR.limit) : Walk.Action Int).run t =
    (.ok 63,t) from by rw [h.hw.tables.gdtr]; rfl)
  spec_bind_rfl
  spec_bind_with (h.hw.canonical_check _ 0 can)
  rfl

theorem highTask (h : Selector.Source inst i t) {sel : Segment_Selector}
    (global : Is_Local_Segment_Selector sel = .ok false) (hidx : Segment_Selector.Index sel = 6) :
    (Load_Segment_Descriptor_High sel).run (DescriptorRead.afterLinear t) =
      (.ok 0,DescriptorRead.afterLinear (DescriptorRead.afterLinear t)) := by
  have h' : Selector.Source inst i (DescriptorRead.afterLinear t) := h.transfer rfl rfl
  unfold Load_Segment_Descriptor_High
  spec_bind_with (highAddress h' global hidx)
  exact h'.hw.linear h'.hw.tables.installed.trHi (by decide)

theorem null (hh : UserState.Hardware inst i t) (hw : w = 16 ∨ w = 32 ∨ w = 64)
    (hw' : w' = 16 ∨ w' = 32) (src : Runtime.Bits w')
    (hn : Is_Null_Segment_Selector (src[0 +: 16]) = .ok true) :
    ∃ r, (Instructions.Operations.LSL w w' src).run t = (.ok (r,false),Lar.failed t w) := by
  rcases hw' with rfl | rfl <;> rcases hw with rfl | rfl | rfl
  all_goals
    refine ⟨?_,?_⟩
    rotate_left
    unfold Instructions.Operations.LSL
    spec_run [Current_Mode => currentMode_run _ (by exact (Walk.supported hh.machine.cr0).toProtectedModePaging)
        (by exact hh.machine.lma),
      Is_Null_Segment_Selector => hn]

theorem kernelCode (hw : w = 16 ∨ w = 32 ∨ w = 64)
    (hw' : w' = 16 ∨ w' = 32) (src : Runtime.Bits w')
    (h : Selector.Source inst i t)
    (hn : Is_Null_Segment_Selector (src[0 +: 16]) = .ok false)
    (hl : Is_Local_Segment_Selector (src[0 +: 16]) = .ok false)
    (hidx : Segment_Selector.Index (src[0 +: 16]) = 1) :
    ∃ r, (Instructions.Operations.LSL w w' src).run t =
      (.ok (r,false),Lar.failed (DescriptorRead.afterLinear t) w) := by
  have within : DescriptorRead.descriptorOffset (src[0 +: 16]) + 8 ≤ 64 := by
    rw [Selector.offset,hidx]
    decide
  have load (seg : Segment) : (Load_Segment_Descriptor (src[0 +: 16]) seg false).run t =
      (.ok (DescriptorRead.loaded seg (src[0 +: 16]) 0x00af9b000000ffff),
        DescriptorRead.afterLinear t) := by
    have hv : Selector.value (src[0 +: 16]) = 0x00af9b000000ffff := by
      unfold Selector.value
      rw [hidx]
      first | rfl | decide
    rw [← hv]
    exact Selector.load h.hw h.gap _ seg hn hl within
  rcases hw' with rfl | rfl <;> rcases hw with rfl | rfl | rfl
  all_goals
    refine ⟨?_,?_⟩
    rotate_left
    unfold Instructions.Operations.LSL
    spec_run [Current_Mode => currentMode_run _ (by exact (Walk.supported h.hw.machine.cr0).toProtectedModePaging)
        (by exact h.hw.machine.lma),
      Is_Null_Segment_Selector => hn, Is_Local_Segment_Selector => hl,
      MonadState.get => get_run _]
    rw [h.hw.tables.gdtr,hidx]
    spec_run [Load_Segment_Descriptor => load _,
      MonadState.get => Selector.user_get (by exact h.hw.cpl),
      Current_Mode => currentMode_run _ (by exact (Walk.supported h.hw.machine.cr0).toProtectedModePaging)
        (by exact h.hw.machine.lma),
      Get_Segment_Type => Lar.kindOf (T := .Non_Conforming_Code_Segment) (by decide +kernel) _ _,
      Is_System_Segment => Lar.sysOf (b := false) (by decide +kernel) _ _,
      Is_Conforming_Code_Segment => Lar.confOf (b := false) (by decide +kernel) _ _,
      Segment_Descriptor.DPL.partial => Lar.dplRun _ _]

theorem kernelData (hw : w = 16 ∨ w = 32 ∨ w = 64)
    (hw' : w' = 16 ∨ w' = 32) (src : Runtime.Bits w')
    (h : Selector.Source inst i t)
    (hn : Is_Null_Segment_Selector (src[0 +: 16]) = .ok false)
    (hl : Is_Local_Segment_Selector (src[0 +: 16]) = .ok false)
    (hidx : Segment_Selector.Index (src[0 +: 16]) = 2) :
    ∃ r, (Instructions.Operations.LSL w w' src).run t =
      (.ok (r,false),Lar.failed (DescriptorRead.afterLinear t) w) := by
  have within : DescriptorRead.descriptorOffset (src[0 +: 16]) + 8 ≤ 64 := by
    rw [Selector.offset,hidx]
    decide
  have load (seg : Segment) : (Load_Segment_Descriptor (src[0 +: 16]) seg false).run t =
      (.ok (DescriptorRead.loaded seg (src[0 +: 16]) 0x00cf93000000ffff),
        DescriptorRead.afterLinear t) := by
    have hv : Selector.value (src[0 +: 16]) = 0x00cf93000000ffff := by
      unfold Selector.value
      rw [hidx]
      first | rfl | decide
    rw [← hv]
    exact Selector.load h.hw h.gap _ seg hn hl within
  rcases hw' with rfl | rfl <;> rcases hw with rfl | rfl | rfl
  all_goals
    refine ⟨?_,?_⟩
    rotate_left
    unfold Instructions.Operations.LSL
    spec_run [Current_Mode => currentMode_run _ (by exact (Walk.supported h.hw.machine.cr0).toProtectedModePaging)
        (by exact h.hw.machine.lma),
      Is_Null_Segment_Selector => hn, Is_Local_Segment_Selector => hl,
      MonadState.get => get_run _]
    rw [h.hw.tables.gdtr,hidx]
    spec_run [Load_Segment_Descriptor => load _,
      MonadState.get => Selector.user_get (by exact h.hw.cpl),
      Current_Mode => currentMode_run _ (by exact (Walk.supported h.hw.machine.cr0).toProtectedModePaging)
        (by exact h.hw.machine.lma),
      Get_Segment_Type => Lar.kindOf (T := .Data_Segment) (by decide +kernel) _ _,
      Is_System_Segment => Lar.sysOf (b := false) (by decide +kernel) _ _,
      Is_Conforming_Code_Segment => Lar.confOf (b := false) (by decide +kernel) _ _,
      Segment_Descriptor.DPL.partial => Lar.dplRun _ _]

theorem absentData (hw : w = 16 ∨ w = 32 ∨ w = 64)
    (hw' : w' = 16 ∨ w' = 32) (src : Runtime.Bits w')
    (h : Selector.Source inst i t)
    (hn : Is_Null_Segment_Selector (src[0 +: 16]) = .ok false)
    (hl : Is_Local_Segment_Selector (src[0 +: 16]) = .ok false)
    (hidx : Segment_Selector.Index (src[0 +: 16]) = 3) :
    ∃ r, (Instructions.Operations.LSL w w' src).run t =
      (.ok (r,false),Lar.failed (DescriptorRead.afterLinear t) w) := by
  have within : DescriptorRead.descriptorOffset (src[0 +: 16]) + 8 ≤ 64 := by
    rw [Selector.offset,hidx]
    decide
  have load (seg : Segment) : (Load_Segment_Descriptor (src[0 +: 16]) seg false).run t =
      (.ok (DescriptorRead.loaded seg (src[0 +: 16]) 0x00cf13000000ffff),
        DescriptorRead.afterLinear t) := by
    have hv : Selector.value (src[0 +: 16]) = 0x00cf13000000ffff := by
      unfold Selector.value
      rw [hidx]
      first | rfl | decide
    rw [← hv]
    exact Selector.load h.hw h.gap _ seg hn hl within
  rcases hw' with rfl | rfl <;> rcases hw with rfl | rfl | rfl
  all_goals
    refine ⟨?_,?_⟩
    rotate_left
    unfold Instructions.Operations.LSL
    spec_run [Current_Mode => currentMode_run _ (by exact (Walk.supported h.hw.machine.cr0).toProtectedModePaging)
        (by exact h.hw.machine.lma),
      Is_Null_Segment_Selector => hn, Is_Local_Segment_Selector => hl,
      MonadState.get => get_run _]
    rw [h.hw.tables.gdtr,hidx]
    spec_run [Load_Segment_Descriptor => load _,
      MonadState.get => Selector.user_get (by exact h.hw.cpl),
      Current_Mode => currentMode_run _ (by exact (Walk.supported h.hw.machine.cr0).toProtectedModePaging)
        (by exact h.hw.machine.lma),
      Get_Segment_Type => Lar.kindOf (T := .Data_Segment) (by decide +kernel) _ _,
      Is_System_Segment => Lar.sysOf (b := false) (by decide +kernel) _ _,
      Is_Conforming_Code_Segment => Lar.confOf (b := false) (by decide +kernel) _ _,
      Segment_Descriptor.DPL.partial => Lar.dplRun _ _]

theorem userData (hw : w = 16 ∨ w = 32 ∨ w = 64)
    (hw' : w' = 16 ∨ w' = 32) (src : Runtime.Bits w')
    (h : Selector.Source inst i t)
    (hn : Is_Null_Segment_Selector (src[0 +: 16]) = .ok false)
    (hl : Is_Local_Segment_Selector (src[0 +: 16]) = .ok false)
    (hidx : Segment_Selector.Index (src[0 +: 16]) = 4) :
    (Instructions.Operations.LSL w w' src).run t =
      (.ok (lslValue w,true),accepted (DescriptorRead.afterLinear t)) := by
  have within : DescriptorRead.descriptorOffset (src[0 +: 16]) + 8 ≤ 64 := by
    rw [Selector.offset,hidx]
    decide
  have load (seg : Segment) : (Load_Segment_Descriptor (src[0 +: 16]) seg false).run t =
      (.ok (DescriptorRead.loaded seg (src[0 +: 16]) 0x00cff3000000ffff),
        DescriptorRead.afterLinear t) := by
    have hv : Selector.value (src[0 +: 16]) = 0x00cff3000000ffff := by
      unfold Selector.value
      rw [hidx]
      first | rfl | decide
    rw [← hv]
    exact Selector.load h.hw h.gap _ seg hn hl within
  rcases hw' with rfl | rfl <;> rcases hw with rfl | rfl | rfl
  all_goals
    unfold Instructions.Operations.LSL
    spec_run [Current_Mode => currentMode_run _ (by exact (Walk.supported h.hw.machine.cr0).toProtectedModePaging)
        (by exact h.hw.machine.lma),
      Is_Null_Segment_Selector => hn, Is_Local_Segment_Selector => hl,
      MonadState.get => get_run _]
    rw [h.hw.tables.gdtr,hidx]
    spec_run [Load_Segment_Descriptor => load _,
      MonadState.get => Selector.user_get (by exact h.hw.cpl),
      Current_Mode => currentMode_run _ (by exact (Walk.supported h.hw.machine.cr0).toProtectedModePaging)
        (by exact h.hw.machine.lma),
      Get_Segment_Type => Lar.kindOf (T := .Data_Segment) (by decide +kernel) _ _,
      Is_System_Segment => Lar.sysOf (b := false) (by decide +kernel) _ _,
      Is_Conforming_Code_Segment => Lar.confOf (b := false) (by decide +kernel) _ _,
      Segment_Descriptor.DPL.partial => Lar.dplRun _ _,
      Get_Segment_Limit => limitOf (L := 4294967295) (by decide +kernel) _ _]
    rw [Lar.rplHigh 0x00cff3000000ffff (by decide) (src[0 +: 16])]
    spec_run [Load_Segment_Descriptor => load _,
      MonadState.get => Selector.user_get (by exact h.hw.cpl),
      Current_Mode => currentMode_run _ (by exact (Walk.supported h.hw.machine.cr0).toProtectedModePaging)
        (by exact h.hw.machine.lma),
      Get_Segment_Type => Lar.kindOf (T := .Data_Segment) (by decide +kernel) _ _,
      Is_System_Segment => Lar.sysOf (b := false) (by decide +kernel) _ _,
      Is_Conforming_Code_Segment => Lar.confOf (b := false) (by decide +kernel) _ _,
      Segment_Descriptor.DPL.partial => Lar.dplRun _ _,
      Get_Segment_Limit => limitOf (L := 4294967295) (by decide +kernel) _ _]
    all_goals rfl

theorem userCode (hw : w = 16 ∨ w = 32 ∨ w = 64)
    (hw' : w' = 16 ∨ w' = 32) (src : Runtime.Bits w')
    (h : Selector.Source inst i t)
    (hn : Is_Null_Segment_Selector (src[0 +: 16]) = .ok false)
    (hl : Is_Local_Segment_Selector (src[0 +: 16]) = .ok false)
    (hidx : Segment_Selector.Index (src[0 +: 16]) = 5) :
    (Instructions.Operations.LSL w w' src).run t =
      (.ok (lslValue w,true),accepted (DescriptorRead.afterLinear t)) := by
  have within : DescriptorRead.descriptorOffset (src[0 +: 16]) + 8 ≤ 64 := by
    rw [Selector.offset,hidx]
    decide
  have load (seg : Segment) : (Load_Segment_Descriptor (src[0 +: 16]) seg false).run t =
      (.ok (DescriptorRead.loaded seg (src[0 +: 16]) 0x00affb000000ffff),
        DescriptorRead.afterLinear t) := by
    have hv : Selector.value (src[0 +: 16]) = 0x00affb000000ffff := by
      unfold Selector.value
      rw [hidx]
      first | rfl | decide
    rw [← hv]
    exact Selector.load h.hw h.gap _ seg hn hl within
  rcases hw' with rfl | rfl <;> rcases hw with rfl | rfl | rfl
  all_goals
    unfold Instructions.Operations.LSL
    spec_run [Current_Mode => currentMode_run _ (by exact (Walk.supported h.hw.machine.cr0).toProtectedModePaging)
        (by exact h.hw.machine.lma),
      Is_Null_Segment_Selector => hn, Is_Local_Segment_Selector => hl,
      MonadState.get => get_run _]
    rw [h.hw.tables.gdtr,hidx]
    spec_run [Load_Segment_Descriptor => load _,
      MonadState.get => Selector.user_get (by exact h.hw.cpl),
      Current_Mode => currentMode_run _ (by exact (Walk.supported h.hw.machine.cr0).toProtectedModePaging)
        (by exact h.hw.machine.lma),
      Get_Segment_Type => Lar.kindOf (T := .Non_Conforming_Code_Segment) (by decide +kernel) _ _,
      Is_System_Segment => Lar.sysOf (b := false) (by decide +kernel) _ _,
      Is_Conforming_Code_Segment => Lar.confOf (b := false) (by decide +kernel) _ _,
      Segment_Descriptor.DPL.partial => Lar.dplRun _ _,
      Get_Segment_Limit => limitOf (L := 4294967295) (by decide +kernel) _ _]
    rw [Lar.rplHigh 0x00affb000000ffff (by decide) (src[0 +: 16])]
    spec_run [Load_Segment_Descriptor => load _,
      MonadState.get => Selector.user_get (by exact h.hw.cpl),
      Current_Mode => currentMode_run _ (by exact (Walk.supported h.hw.machine.cr0).toProtectedModePaging)
        (by exact h.hw.machine.lma),
      Get_Segment_Type => Lar.kindOf (T := .Non_Conforming_Code_Segment) (by decide +kernel) _ _,
      Is_System_Segment => Lar.sysOf (b := false) (by decide +kernel) _ _,
      Is_Conforming_Code_Segment => Lar.confOf (b := false) (by decide +kernel) _ _,
      Segment_Descriptor.DPL.partial => Lar.dplRun _ _,
      Get_Segment_Limit => limitOf (L := 4294967295) (by decide +kernel) _ _]
    all_goals rfl

theorem busyTask (hw : w = 16 ∨ w = 32 ∨ w = 64)
    (hw' : w' = 16 ∨ w' = 32) (src : Runtime.Bits w')
    (h : Selector.Source inst i t)
    (hn : Is_Null_Segment_Selector (src[0 +: 16]) = .ok false)
    (hl : Is_Local_Segment_Selector (src[0 +: 16]) = .ok false)
    (hidx : Segment_Selector.Index (src[0 +: 16]) = 6) :
    ∃ r, (Instructions.Operations.LSL w w' src).run t =
      (.ok (r,false),Lar.failed (DescriptorRead.afterLinear (DescriptorRead.afterLinear t)) w) := by
  have within : DescriptorRead.descriptorOffset (src[0 +: 16]) + 8 ≤ 64 := by
    rw [Selector.offset,hidx]
    decide
  have load (seg : Segment) : (Load_Segment_Descriptor (src[0 +: 16]) seg false).run t =
      (.ok (DescriptorRead.loaded seg (src[0 +: 16]) 0x01008b2020002068),
        DescriptorRead.afterLinear t) := by
    have hv : Selector.value (src[0 +: 16]) = 0x01008b2020002068 := by
      unfold Selector.value
      rw [hidx]
      first | rfl | decide
    rw [← hv]
    exact Selector.load h.hw h.gap _ seg hn hl within
  have high := highTask h hl hidx
  rcases hw' with rfl | rfl <;> rcases hw with rfl | rfl | rfl
  all_goals
    refine ⟨?_,?_⟩
    rotate_left
    unfold Instructions.Operations.LSL
    spec_run [Current_Mode => currentMode_run _ (by exact (Walk.supported h.hw.machine.cr0).toProtectedModePaging)
        (by exact h.hw.machine.lma),
      Is_Null_Segment_Selector => hn, Is_Local_Segment_Selector => hl,
      MonadState.get => get_run _]
    rw [h.hw.tables.gdtr,hidx]
    spec_run [Load_Segment_Descriptor => load _,
      MonadState.get => Selector.user_get (by exact h.hw.cpl),
      Current_Mode => currentMode_run _ (by exact (Walk.supported h.hw.machine.cr0).toProtectedModePaging)
        (by exact h.hw.machine.lma),
      Get_Segment_Type => Lar.kindOf (T := .System_TSS_Busy) (by decide +kernel) _ _,
      Is_System_Segment => Lar.sysOf (b := true) (by decide +kernel) _ _,
      Is_Conforming_Code_Segment => Lar.confOf (b := false) (by decide +kernel) _ _,
      Segment_Descriptor.DPL.partial => Lar.dplRun _ _,
      Load_Segment_Descriptor_High => high]

theorem reservedZero (hw : w = 16 ∨ w = 32 ∨ w = 64)
    (hw' : w' = 16 ∨ w' = 32) (src : Runtime.Bits w')
    (h : Selector.Source inst i t)
    (hn : Is_Null_Segment_Selector (src[0 +: 16]) = .ok false)
    (hl : Is_Local_Segment_Selector (src[0 +: 16]) = .ok false)
    (hidx : Segment_Selector.Index (src[0 +: 16]) = 7) :
    ∃ r, (Instructions.Operations.LSL w w' src).run t =
      (.ok (r,false),Lar.failed (DescriptorRead.afterLinear t) w) := by
  have within : DescriptorRead.descriptorOffset (src[0 +: 16]) + 8 ≤ 64 := by
    rw [Selector.offset,hidx]
    decide
  have load (seg : Segment) : (Load_Segment_Descriptor (src[0 +: 16]) seg false).run t =
      (.ok (DescriptorRead.loaded seg (src[0 +: 16]) 0),
        DescriptorRead.afterLinear t) := by
    have hv : Selector.value (src[0 +: 16]) = 0 := by
      unfold Selector.value
      rw [hidx]
      first | rfl | decide
    rw [← hv]
    exact Selector.load h.hw h.gap _ seg hn hl within
  rcases hw' with rfl | rfl <;> rcases hw with rfl | rfl | rfl
  all_goals
    refine ⟨?_,?_⟩
    rotate_left
    unfold Instructions.Operations.LSL
    spec_run [Current_Mode => currentMode_run _ (by exact (Walk.supported h.hw.machine.cr0).toProtectedModePaging)
        (by exact h.hw.machine.lma),
      Is_Null_Segment_Selector => hn, Is_Local_Segment_Selector => hl,
      MonadState.get => get_run _]
    rw [h.hw.tables.gdtr,hidx]
    spec_run [Load_Segment_Descriptor => load _,
      MonadState.get => Selector.user_get (by exact h.hw.cpl),
      Current_Mode => currentMode_run _ (by exact (Walk.supported h.hw.machine.cr0).toProtectedModePaging)
        (by exact h.hw.machine.lma),
      Get_Segment_Type => Lar.kindOf (T := .System_Reserved_Zero) (by decide +kernel) _ _,
      Is_System_Segment => Lar.sysOf (b := true) (by decide +kernel) _ _,
      Is_Conforming_Code_Segment => Lar.confOf (b := false) (by decide +kernel) _ _,
      Segment_Descriptor.DPL.partial => Lar.dplRun _ _]

theorem outside (hw : w = 16 ∨ w = 32 ∨ w = 64)
    (hw' : w' = 16 ∨ w' = 32) (src : Runtime.Bits w')
    (h : Selector.Source inst i t)
    (hn : Is_Null_Segment_Selector (src[0 +: 16]) = .ok false)
    (hl : Is_Local_Segment_Selector (src[0 +: 16]) = .ok false)
    (out : ¬ DescriptorRead.descriptorOffset (src[0 +: 16]) + 8 ≤ 64) :
    ∃ r, (Instructions.Operations.LSL w w' src).run t = (.ok (r,false),Lar.failed t w) := by
  have lim : Runtime.Unsigned t.GDTR.limit = 63 := by
    rw [h.hw.tables.gdtr]
    rfl
  have big : decide (Runtime.Unsigned (Runtime.concatBits (leftSize := 13) (rightSize := 3)
      (Segment_Selector.Index (src[0 +: 16])) (0b000 : Runtime.Bits 3)) + 8 - 1 > (63 : Int)) =
      true := by
    unfold DescriptorRead.descriptorOffset at out
    unfold Runtime.Unsigned
    exact decide_eq_true (by omega)
  rcases hw' with rfl | rfl <;> rcases hw with rfl | rfl | rfl
  all_goals
    refine ⟨?_,?_⟩
    rotate_left
    unfold Instructions.Operations.LSL
    spec_run [Current_Mode => currentMode_run _ (by exact (Walk.supported h.hw.machine.cr0).toProtectedModePaging)
        (by exact h.hw.machine.lma),
      Is_Null_Segment_Selector => hn, Is_Local_Segment_Selector => hl,
      MonadState.get => get_run _]
    rw [lim]
    simp only [big]
    spec_run [MonadState.get => get_run _]
    all_goals rfl

theorem ldt (hw : w = 16 ∨ w = 32 ∨ w = 64)
    (hw' : w' = 16 ∨ w' = 32) (src : Runtime.Bits w')
    (h : Selector.Source inst i t)
    (hn : Is_Null_Segment_Selector (src[0 +: 16]) = .ok false)
    (hl : Is_Local_Segment_Selector (src[0 +: 16]) = .ok true) :
    ∃ r, (Instructions.Operations.LSL w w' src).run t = (.ok (r,false),Lar.failed t w) := by
  have base : Get_Segment_Base t.LDTR = .ok 0 := by
    rw [h.ldtr]
    rfl
  have limit : Get_Segment_Limit t.LDTR = .ok 0 := by
    rw [h.ldtr]
    rfl
  have big : decide (Runtime.Unsigned (Runtime.concatBits (leftSize := 13) (rightSize := 3)
      (Segment_Selector.Index (src[0 +: 16])) (0b000 : Runtime.Bits 3)) + 8 - 1 > (0 : Int)) =
      true := by
    unfold Runtime.Unsigned
    exact decide_eq_true (by omega)
  rcases hw' with rfl | rfl <;> rcases hw with rfl | rfl | rfl
  all_goals
    refine ⟨?_,?_⟩
    rotate_left
    unfold Instructions.Operations.LSL
    spec_run [Current_Mode => currentMode_run _ (by exact (Walk.supported h.hw.machine.cr0).toProtectedModePaging)
        (by exact h.hw.machine.lma),
      Is_Null_Segment_Selector => hn, Is_Local_Segment_Selector => hl,
      MonadState.get => get_run _, Get_Segment_Base => base, Get_Segment_Limit => limit]
    simp only [big]
    spec_run [MonadState.get => get_run _]
    all_goals rfl

end Kernel.Proofs.Direct.UserInstr.Lsl
