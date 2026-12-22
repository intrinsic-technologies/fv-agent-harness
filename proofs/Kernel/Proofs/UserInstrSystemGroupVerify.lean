import Kernel.Proofs.UserInstrSystemGroupSixStore

namespace Kernel.Proofs.Direct.UserInstr.Verify
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Statement
open scoped X86.Machine.Hardware X86.Runtime.Syntax
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

def flagged (t : BusCpu) (zf : BitVec 1) : BusCpu := {t with RFLAGS := Runtime.setSlice t.RFLAGS 6 1 zf}

private theorem fromOption {α : Type} {e : Except (Runtime.Error Empty) α} {v : α}
    (h : e.toOption = some v) : e = .ok v := by
  cases e
  · contradiction
  · exact congrArg Except.ok (Option.some.inj h)

theorem sysAny {v : Addr} {b : Bool} (h : (Is_System_Segment (Lar.bare v)).toOption = some b)
    (seg : Segment) (hd : seg.descriptor = .ofValue v) (hv : seg.descriptor_valid = some true) :
    Is_System_Segment seg = .ok b := by
  have e : Is_System_Segment seg = Is_System_Segment (Lar.bare v) := by
    cases seg
    simp only at hd hv
    subst hd hv
    rfl
  exact e.trans (fromOption h)

theorem confAny {v : Addr} {b : Bool} (h : (Is_Conforming_Code_Segment (Lar.bare v)).toOption = some b)
    (seg : Segment) (hd : seg.descriptor = .ofValue v) :
    Is_Conforming_Code_Segment seg = .ok b := by
  have e : Is_Conforming_Code_Segment seg = Is_Conforming_Code_Segment (Lar.bare v) := by
    cases seg
    simp only at hd
    subst hd
    rfl
  exact e.trans (fromOption h)

theorem dataAny {v : Addr} {b : Bool} (h : (Is_Data_Segment (Lar.bare v)).toOption = some b)
    (seg : Segment) (hd : seg.descriptor = .ofValue v) :
    Is_Data_Segment seg = .ok b := by
  have e : Is_Data_Segment seg = Is_Data_Segment (Lar.bare v) := by
    cases seg
    simp only at hd
    subst hd
    rfl
  exact e.trans (fromOption h)

variable (v : Addr) (s : BusCpu)

theorem codeRun : (Segment_Descriptor.Code.partial (Runtime.InitializedBits.ofValue v) :
    Walk.Action Runtime.Bit).run s = (.ok (v.extractLsb' 43 1),s) := by
  simp only [Segment_Descriptor.Code.partial,readSlice_ofValue]
  rfl

theorem rRun : (Segment_Descriptor.R.partial (Runtime.InitializedBits.ofValue v) :
    Walk.Action Runtime.Bit).run s = (.ok (v.extractLsb' 41 1),s) := by
  simp only [Segment_Descriptor.R.partial,readSlice_ofValue]
  rfl

variable {v s}

theorem bitFalse : Bit false = .ok 0 := rfl
theorem bitTrue : Bit true = .ok 1 := rfl

theorem rplBelow (v : Addr) (hv : (BitVec.extractLsb' 45 2 v).toNat = 3) (sel : Segment_Selector) :
    decide (Runtime.Unsigned (Segment_Selector.RPL sel) >
      Runtime.Unsigned (BitVec.extractLsb' 45 2 v)) = false := by
  have h : (Segment_Selector.RPL sel).toNat < 4 := (Segment_Selector.RPL sel).isLt
  exact decide_eq_false (by unfold Runtime.Unsigned; rw [hv]; omega)

variable [inst : Bindings] {i : Fin 16} {t : BusCpu}

theorem entry1R (h : Selector.Source inst i t) (src : BitVec 16)
    (hn : Is_Null_Segment_Selector src = .ok false)
    (hl : Is_Local_Segment_Selector src = .ok false)
    (hidx : Segment_Selector.Index src = 1) :
    (Instructions.Operations.VERRW true src).run t =
      (.ok (),flagged (DescriptorRead.afterLinear t) 0) := by
  have within : DescriptorRead.descriptorOffset src + 8 ≤ 64 := by
    rw [Selector.offset,hidx]
    decide
  have word : WordAt t.external.ram (0x1200000#64 + BitVec.ofNat 64 (8 * 1)) 0x00af9b000000ffff := by
    have w := Selector.word h.hw.tables.installed h.gap src hn hl within
    have hv : Selector.value src = 0x00af9b000000ffff := by
      unfold Selector.value
      rw [hidx]
      first | rfl | decide
    unfold DescriptorRead.gdtAddress at w
    rw [Selector.offset,hidx,hv] at w
    exact w
  unfold Instructions.Operations.VERRW
  spec_run [Is_Null_Segment_Selector => hn, Is_Local_Segment_Selector => hl,
    MonadState.get => get_run _, Runtime.readInitialized => Selector.invalid_ldt (by exact h.ldtr)]
  rw [h.hw.tables.gdtr,hidx]
  spec_run [Is_Null_Segment_Selector => hn, Is_Local_Segment_Selector => hl,
      MonadState.get => Selector.user_get (by exact h.hw.cpl),
      Runtime.readInitialized => Selector.invalid_ldt (by exact h.ldtr),
      Linear_Mem_Read => h.hw.linear word (by decide),
      Is_System_Segment => sysAny (v := 0x00af9b000000ffff) (b := false) (by decide +kernel) _ rfl rfl,
      Is_Conforming_Code_Segment => confAny (v := 0x00af9b000000ffff) (b := false) (by decide +kernel) _ rfl,
      Is_Data_Segment => dataAny (v := 0x00af9b000000ffff) (b := false) (by decide +kernel) _ rfl,
      Segment_Descriptor.Code.partial => codeRun _ _, Segment_Descriptor.R.partial => rRun _ _,
      Segment_Descriptor.DPL.partial => Lar.dplRun _ _, Bit => bitFalse]
  all_goals rfl

theorem entry1W (h : Selector.Source inst i t) (src : BitVec 16)
    (hn : Is_Null_Segment_Selector src = .ok false)
    (hl : Is_Local_Segment_Selector src = .ok false)
    (hidx : Segment_Selector.Index src = 1) :
    (Instructions.Operations.VERRW false src).run t =
      (.ok (),flagged (DescriptorRead.afterLinear t) 0) := by
  have within : DescriptorRead.descriptorOffset src + 8 ≤ 64 := by
    rw [Selector.offset,hidx]
    decide
  have word : WordAt t.external.ram (0x1200000#64 + BitVec.ofNat 64 (8 * 1)) 0x00af9b000000ffff := by
    have w := Selector.word h.hw.tables.installed h.gap src hn hl within
    have hv : Selector.value src = 0x00af9b000000ffff := by
      unfold Selector.value
      rw [hidx]
      first | rfl | decide
    unfold DescriptorRead.gdtAddress at w
    rw [Selector.offset,hidx,hv] at w
    exact w
  unfold Instructions.Operations.VERRW
  spec_run [Is_Null_Segment_Selector => hn, Is_Local_Segment_Selector => hl,
    MonadState.get => get_run _, Runtime.readInitialized => Selector.invalid_ldt (by exact h.ldtr)]
  rw [h.hw.tables.gdtr,hidx]
  spec_run [Is_Null_Segment_Selector => hn, Is_Local_Segment_Selector => hl,
      MonadState.get => Selector.user_get (by exact h.hw.cpl),
      Runtime.readInitialized => Selector.invalid_ldt (by exact h.ldtr),
      Linear_Mem_Read => h.hw.linear word (by decide),
      Is_System_Segment => sysAny (v := 0x00af9b000000ffff) (b := false) (by decide +kernel) _ rfl rfl,
      Is_Conforming_Code_Segment => confAny (v := 0x00af9b000000ffff) (b := false) (by decide +kernel) _ rfl,
      Is_Data_Segment => dataAny (v := 0x00af9b000000ffff) (b := false) (by decide +kernel) _ rfl,
      Segment_Descriptor.Code.partial => codeRun _ _, Segment_Descriptor.R.partial => rRun _ _,
      Segment_Descriptor.DPL.partial => Lar.dplRun _ _, Bit => bitFalse]
  all_goals rfl

theorem entry2R (h : Selector.Source inst i t) (src : BitVec 16)
    (hn : Is_Null_Segment_Selector src = .ok false)
    (hl : Is_Local_Segment_Selector src = .ok false)
    (hidx : Segment_Selector.Index src = 2) :
    (Instructions.Operations.VERRW true src).run t =
      (.ok (),flagged (DescriptorRead.afterLinear t) 0) := by
  have within : DescriptorRead.descriptorOffset src + 8 ≤ 64 := by
    rw [Selector.offset,hidx]
    decide
  have word : WordAt t.external.ram (0x1200000#64 + BitVec.ofNat 64 (8 * 2)) 0x00cf93000000ffff := by
    have w := Selector.word h.hw.tables.installed h.gap src hn hl within
    have hv : Selector.value src = 0x00cf93000000ffff := by
      unfold Selector.value
      rw [hidx]
      first | rfl | decide
    unfold DescriptorRead.gdtAddress at w
    rw [Selector.offset,hidx,hv] at w
    exact w
  unfold Instructions.Operations.VERRW
  spec_run [Is_Null_Segment_Selector => hn, Is_Local_Segment_Selector => hl,
    MonadState.get => get_run _, Runtime.readInitialized => Selector.invalid_ldt (by exact h.ldtr)]
  rw [h.hw.tables.gdtr,hidx]
  spec_run [Is_Null_Segment_Selector => hn, Is_Local_Segment_Selector => hl,
      MonadState.get => Selector.user_get (by exact h.hw.cpl),
      Runtime.readInitialized => Selector.invalid_ldt (by exact h.ldtr),
      Linear_Mem_Read => h.hw.linear word (by decide),
      Is_System_Segment => sysAny (v := 0x00cf93000000ffff) (b := false) (by decide +kernel) _ rfl rfl,
      Is_Conforming_Code_Segment => confAny (v := 0x00cf93000000ffff) (b := false) (by decide +kernel) _ rfl,
      Is_Data_Segment => dataAny (v := 0x00cf93000000ffff) (b := true) (by decide +kernel) _ rfl,
      Segment_Descriptor.Code.partial => codeRun _ _, Segment_Descriptor.R.partial => rRun _ _,
      Segment_Descriptor.DPL.partial => Lar.dplRun _ _, Bit => bitFalse]
  all_goals rfl

theorem entry2W (h : Selector.Source inst i t) (src : BitVec 16)
    (hn : Is_Null_Segment_Selector src = .ok false)
    (hl : Is_Local_Segment_Selector src = .ok false)
    (hidx : Segment_Selector.Index src = 2) :
    (Instructions.Operations.VERRW false src).run t =
      (.ok (),flagged (DescriptorRead.afterLinear t) 0) := by
  have within : DescriptorRead.descriptorOffset src + 8 ≤ 64 := by
    rw [Selector.offset,hidx]
    decide
  have word : WordAt t.external.ram (0x1200000#64 + BitVec.ofNat 64 (8 * 2)) 0x00cf93000000ffff := by
    have w := Selector.word h.hw.tables.installed h.gap src hn hl within
    have hv : Selector.value src = 0x00cf93000000ffff := by
      unfold Selector.value
      rw [hidx]
      first | rfl | decide
    unfold DescriptorRead.gdtAddress at w
    rw [Selector.offset,hidx,hv] at w
    exact w
  unfold Instructions.Operations.VERRW
  spec_run [Is_Null_Segment_Selector => hn, Is_Local_Segment_Selector => hl,
    MonadState.get => get_run _, Runtime.readInitialized => Selector.invalid_ldt (by exact h.ldtr)]
  rw [h.hw.tables.gdtr,hidx]
  spec_run [Is_Null_Segment_Selector => hn, Is_Local_Segment_Selector => hl,
      MonadState.get => Selector.user_get (by exact h.hw.cpl),
      Runtime.readInitialized => Selector.invalid_ldt (by exact h.ldtr),
      Linear_Mem_Read => h.hw.linear word (by decide),
      Is_System_Segment => sysAny (v := 0x00cf93000000ffff) (b := false) (by decide +kernel) _ rfl rfl,
      Is_Conforming_Code_Segment => confAny (v := 0x00cf93000000ffff) (b := false) (by decide +kernel) _ rfl,
      Is_Data_Segment => dataAny (v := 0x00cf93000000ffff) (b := true) (by decide +kernel) _ rfl,
      Segment_Descriptor.Code.partial => codeRun _ _, Segment_Descriptor.R.partial => rRun _ _,
      Segment_Descriptor.DPL.partial => Lar.dplRun _ _, Bit => bitFalse]
  all_goals rfl

theorem entry3R (h : Selector.Source inst i t) (src : BitVec 16)
    (hn : Is_Null_Segment_Selector src = .ok false)
    (hl : Is_Local_Segment_Selector src = .ok false)
    (hidx : Segment_Selector.Index src = 3) :
    (Instructions.Operations.VERRW true src).run t =
      (.ok (),flagged (DescriptorRead.afterLinear t) 0) := by
  have within : DescriptorRead.descriptorOffset src + 8 ≤ 64 := by
    rw [Selector.offset,hidx]
    decide
  have word : WordAt t.external.ram (0x1200000#64 + BitVec.ofNat 64 (8 * 3)) 0x00cf13000000ffff := by
    have w := Selector.word h.hw.tables.installed h.gap src hn hl within
    have hv : Selector.value src = 0x00cf13000000ffff := by
      unfold Selector.value
      rw [hidx]
      first | rfl | decide
    unfold DescriptorRead.gdtAddress at w
    rw [Selector.offset,hidx,hv] at w
    exact w
  unfold Instructions.Operations.VERRW
  spec_run [Is_Null_Segment_Selector => hn, Is_Local_Segment_Selector => hl,
    MonadState.get => get_run _, Runtime.readInitialized => Selector.invalid_ldt (by exact h.ldtr)]
  rw [h.hw.tables.gdtr,hidx]
  spec_run [Is_Null_Segment_Selector => hn, Is_Local_Segment_Selector => hl,
      MonadState.get => Selector.user_get (by exact h.hw.cpl),
      Runtime.readInitialized => Selector.invalid_ldt (by exact h.ldtr),
      Linear_Mem_Read => h.hw.linear word (by decide),
      Is_System_Segment => sysAny (v := 0x00cf13000000ffff) (b := false) (by decide +kernel) _ rfl rfl,
      Is_Conforming_Code_Segment => confAny (v := 0x00cf13000000ffff) (b := false) (by decide +kernel) _ rfl,
      Is_Data_Segment => dataAny (v := 0x00cf13000000ffff) (b := true) (by decide +kernel) _ rfl,
      Segment_Descriptor.Code.partial => codeRun _ _, Segment_Descriptor.R.partial => rRun _ _,
      Segment_Descriptor.DPL.partial => Lar.dplRun _ _, Bit => bitFalse]
  all_goals rfl

theorem entry3W (h : Selector.Source inst i t) (src : BitVec 16)
    (hn : Is_Null_Segment_Selector src = .ok false)
    (hl : Is_Local_Segment_Selector src = .ok false)
    (hidx : Segment_Selector.Index src = 3) :
    (Instructions.Operations.VERRW false src).run t =
      (.ok (),flagged (DescriptorRead.afterLinear t) 0) := by
  have within : DescriptorRead.descriptorOffset src + 8 ≤ 64 := by
    rw [Selector.offset,hidx]
    decide
  have word : WordAt t.external.ram (0x1200000#64 + BitVec.ofNat 64 (8 * 3)) 0x00cf13000000ffff := by
    have w := Selector.word h.hw.tables.installed h.gap src hn hl within
    have hv : Selector.value src = 0x00cf13000000ffff := by
      unfold Selector.value
      rw [hidx]
      first | rfl | decide
    unfold DescriptorRead.gdtAddress at w
    rw [Selector.offset,hidx,hv] at w
    exact w
  unfold Instructions.Operations.VERRW
  spec_run [Is_Null_Segment_Selector => hn, Is_Local_Segment_Selector => hl,
    MonadState.get => get_run _, Runtime.readInitialized => Selector.invalid_ldt (by exact h.ldtr)]
  rw [h.hw.tables.gdtr,hidx]
  spec_run [Is_Null_Segment_Selector => hn, Is_Local_Segment_Selector => hl,
      MonadState.get => Selector.user_get (by exact h.hw.cpl),
      Runtime.readInitialized => Selector.invalid_ldt (by exact h.ldtr),
      Linear_Mem_Read => h.hw.linear word (by decide),
      Is_System_Segment => sysAny (v := 0x00cf13000000ffff) (b := false) (by decide +kernel) _ rfl rfl,
      Is_Conforming_Code_Segment => confAny (v := 0x00cf13000000ffff) (b := false) (by decide +kernel) _ rfl,
      Is_Data_Segment => dataAny (v := 0x00cf13000000ffff) (b := true) (by decide +kernel) _ rfl,
      Segment_Descriptor.Code.partial => codeRun _ _, Segment_Descriptor.R.partial => rRun _ _,
      Segment_Descriptor.DPL.partial => Lar.dplRun _ _, Bit => bitFalse]
  all_goals rfl

theorem entry4R (h : Selector.Source inst i t) (src : BitVec 16)
    (hn : Is_Null_Segment_Selector src = .ok false)
    (hl : Is_Local_Segment_Selector src = .ok false)
    (hidx : Segment_Selector.Index src = 4) :
    (Instructions.Operations.VERRW true src).run t =
      (.ok (),flagged (DescriptorRead.afterLinear t) 1) := by
  have within : DescriptorRead.descriptorOffset src + 8 ≤ 64 := by
    rw [Selector.offset,hidx]
    decide
  have word : WordAt t.external.ram (0x1200000#64 + BitVec.ofNat 64 (8 * 4)) 0x00cff3000000ffff := by
    have w := Selector.word h.hw.tables.installed h.gap src hn hl within
    have hv : Selector.value src = 0x00cff3000000ffff := by
      unfold Selector.value
      rw [hidx]
      first | rfl | decide
    unfold DescriptorRead.gdtAddress at w
    rw [Selector.offset,hidx,hv] at w
    exact w
  unfold Instructions.Operations.VERRW
  spec_run [Is_Null_Segment_Selector => hn, Is_Local_Segment_Selector => hl,
    MonadState.get => get_run _, Runtime.readInitialized => Selector.invalid_ldt (by exact h.ldtr)]
  rw [h.hw.tables.gdtr,hidx]
  spec_run [Is_Null_Segment_Selector => hn, Is_Local_Segment_Selector => hl,
      MonadState.get => Selector.user_get (by exact h.hw.cpl),
      Runtime.readInitialized => Selector.invalid_ldt (by exact h.ldtr),
      Linear_Mem_Read => h.hw.linear word (by decide),
      Is_System_Segment => sysAny (v := 0x00cff3000000ffff) (b := false) (by decide +kernel) _ rfl rfl,
      Is_Conforming_Code_Segment => confAny (v := 0x00cff3000000ffff) (b := false) (by decide +kernel) _ rfl,
      Is_Data_Segment => dataAny (v := 0x00cff3000000ffff) (b := true) (by decide +kernel) _ rfl,
      Segment_Descriptor.Code.partial => codeRun _ _, Segment_Descriptor.R.partial => rRun _ _,
      Segment_Descriptor.DPL.partial => Lar.dplRun _ _, Bit => bitTrue]
  rw [rplBelow 0x00cff3000000ffff (by decide) src]
  spec_run [Is_Null_Segment_Selector => hn, Is_Local_Segment_Selector => hl,
      MonadState.get => Selector.user_get (by exact h.hw.cpl),
      Runtime.readInitialized => Selector.invalid_ldt (by exact h.ldtr),
      Linear_Mem_Read => h.hw.linear word (by decide),
      Is_System_Segment => sysAny (v := 0x00cff3000000ffff) (b := false) (by decide +kernel) _ rfl rfl,
      Is_Conforming_Code_Segment => confAny (v := 0x00cff3000000ffff) (b := false) (by decide +kernel) _ rfl,
      Is_Data_Segment => dataAny (v := 0x00cff3000000ffff) (b := true) (by decide +kernel) _ rfl,
      Segment_Descriptor.Code.partial => codeRun _ _, Segment_Descriptor.R.partial => rRun _ _,
      Segment_Descriptor.DPL.partial => Lar.dplRun _ _, Bit => bitTrue]
  all_goals rfl

theorem entry4W (h : Selector.Source inst i t) (src : BitVec 16)
    (hn : Is_Null_Segment_Selector src = .ok false)
    (hl : Is_Local_Segment_Selector src = .ok false)
    (hidx : Segment_Selector.Index src = 4) :
    (Instructions.Operations.VERRW false src).run t =
      (.ok (),flagged (DescriptorRead.afterLinear t) 1) := by
  have within : DescriptorRead.descriptorOffset src + 8 ≤ 64 := by
    rw [Selector.offset,hidx]
    decide
  have word : WordAt t.external.ram (0x1200000#64 + BitVec.ofNat 64 (8 * 4)) 0x00cff3000000ffff := by
    have w := Selector.word h.hw.tables.installed h.gap src hn hl within
    have hv : Selector.value src = 0x00cff3000000ffff := by
      unfold Selector.value
      rw [hidx]
      first | rfl | decide
    unfold DescriptorRead.gdtAddress at w
    rw [Selector.offset,hidx,hv] at w
    exact w
  unfold Instructions.Operations.VERRW
  spec_run [Is_Null_Segment_Selector => hn, Is_Local_Segment_Selector => hl,
    MonadState.get => get_run _, Runtime.readInitialized => Selector.invalid_ldt (by exact h.ldtr)]
  rw [h.hw.tables.gdtr,hidx]
  spec_run [Is_Null_Segment_Selector => hn, Is_Local_Segment_Selector => hl,
      MonadState.get => Selector.user_get (by exact h.hw.cpl),
      Runtime.readInitialized => Selector.invalid_ldt (by exact h.ldtr),
      Linear_Mem_Read => h.hw.linear word (by decide),
      Is_System_Segment => sysAny (v := 0x00cff3000000ffff) (b := false) (by decide +kernel) _ rfl rfl,
      Is_Conforming_Code_Segment => confAny (v := 0x00cff3000000ffff) (b := false) (by decide +kernel) _ rfl,
      Is_Data_Segment => dataAny (v := 0x00cff3000000ffff) (b := true) (by decide +kernel) _ rfl,
      Segment_Descriptor.Code.partial => codeRun _ _, Segment_Descriptor.R.partial => rRun _ _,
      Segment_Descriptor.DPL.partial => Lar.dplRun _ _, Bit => bitTrue]
  rw [rplBelow 0x00cff3000000ffff (by decide) src]
  spec_run [Is_Null_Segment_Selector => hn, Is_Local_Segment_Selector => hl,
      MonadState.get => Selector.user_get (by exact h.hw.cpl),
      Runtime.readInitialized => Selector.invalid_ldt (by exact h.ldtr),
      Linear_Mem_Read => h.hw.linear word (by decide),
      Is_System_Segment => sysAny (v := 0x00cff3000000ffff) (b := false) (by decide +kernel) _ rfl rfl,
      Is_Conforming_Code_Segment => confAny (v := 0x00cff3000000ffff) (b := false) (by decide +kernel) _ rfl,
      Is_Data_Segment => dataAny (v := 0x00cff3000000ffff) (b := true) (by decide +kernel) _ rfl,
      Segment_Descriptor.Code.partial => codeRun _ _, Segment_Descriptor.R.partial => rRun _ _,
      Segment_Descriptor.DPL.partial => Lar.dplRun _ _, Bit => bitTrue]
  all_goals rfl

theorem entry5R (h : Selector.Source inst i t) (src : BitVec 16)
    (hn : Is_Null_Segment_Selector src = .ok false)
    (hl : Is_Local_Segment_Selector src = .ok false)
    (hidx : Segment_Selector.Index src = 5) :
    (Instructions.Operations.VERRW true src).run t =
      (.ok (),flagged (DescriptorRead.afterLinear t) 1) := by
  have within : DescriptorRead.descriptorOffset src + 8 ≤ 64 := by
    rw [Selector.offset,hidx]
    decide
  have word : WordAt t.external.ram (0x1200000#64 + BitVec.ofNat 64 (8 * 5)) 0x00affb000000ffff := by
    have w := Selector.word h.hw.tables.installed h.gap src hn hl within
    have hv : Selector.value src = 0x00affb000000ffff := by
      unfold Selector.value
      rw [hidx]
      first | rfl | decide
    unfold DescriptorRead.gdtAddress at w
    rw [Selector.offset,hidx,hv] at w
    exact w
  unfold Instructions.Operations.VERRW
  spec_run [Is_Null_Segment_Selector => hn, Is_Local_Segment_Selector => hl,
    MonadState.get => get_run _, Runtime.readInitialized => Selector.invalid_ldt (by exact h.ldtr)]
  rw [h.hw.tables.gdtr,hidx]
  spec_run [Is_Null_Segment_Selector => hn, Is_Local_Segment_Selector => hl,
      MonadState.get => Selector.user_get (by exact h.hw.cpl),
      Runtime.readInitialized => Selector.invalid_ldt (by exact h.ldtr),
      Linear_Mem_Read => h.hw.linear word (by decide),
      Is_System_Segment => sysAny (v := 0x00affb000000ffff) (b := false) (by decide +kernel) _ rfl rfl,
      Is_Conforming_Code_Segment => confAny (v := 0x00affb000000ffff) (b := false) (by decide +kernel) _ rfl,
      Is_Data_Segment => dataAny (v := 0x00affb000000ffff) (b := false) (by decide +kernel) _ rfl,
      Segment_Descriptor.Code.partial => codeRun _ _, Segment_Descriptor.R.partial => rRun _ _,
      Segment_Descriptor.DPL.partial => Lar.dplRun _ _, Bit => bitTrue]
  rw [rplBelow 0x00affb000000ffff (by decide) src]
  spec_run [Is_Null_Segment_Selector => hn, Is_Local_Segment_Selector => hl,
      MonadState.get => Selector.user_get (by exact h.hw.cpl),
      Runtime.readInitialized => Selector.invalid_ldt (by exact h.ldtr),
      Linear_Mem_Read => h.hw.linear word (by decide),
      Is_System_Segment => sysAny (v := 0x00affb000000ffff) (b := false) (by decide +kernel) _ rfl rfl,
      Is_Conforming_Code_Segment => confAny (v := 0x00affb000000ffff) (b := false) (by decide +kernel) _ rfl,
      Is_Data_Segment => dataAny (v := 0x00affb000000ffff) (b := false) (by decide +kernel) _ rfl,
      Segment_Descriptor.Code.partial => codeRun _ _, Segment_Descriptor.R.partial => rRun _ _,
      Segment_Descriptor.DPL.partial => Lar.dplRun _ _, Bit => bitTrue]
  all_goals rfl

theorem entry5W (h : Selector.Source inst i t) (src : BitVec 16)
    (hn : Is_Null_Segment_Selector src = .ok false)
    (hl : Is_Local_Segment_Selector src = .ok false)
    (hidx : Segment_Selector.Index src = 5) :
    (Instructions.Operations.VERRW false src).run t =
      (.ok (),flagged (DescriptorRead.afterLinear t) 0) := by
  have within : DescriptorRead.descriptorOffset src + 8 ≤ 64 := by
    rw [Selector.offset,hidx]
    decide
  have word : WordAt t.external.ram (0x1200000#64 + BitVec.ofNat 64 (8 * 5)) 0x00affb000000ffff := by
    have w := Selector.word h.hw.tables.installed h.gap src hn hl within
    have hv : Selector.value src = 0x00affb000000ffff := by
      unfold Selector.value
      rw [hidx]
      first | rfl | decide
    unfold DescriptorRead.gdtAddress at w
    rw [Selector.offset,hidx,hv] at w
    exact w
  unfold Instructions.Operations.VERRW
  spec_run [Is_Null_Segment_Selector => hn, Is_Local_Segment_Selector => hl,
    MonadState.get => get_run _, Runtime.readInitialized => Selector.invalid_ldt (by exact h.ldtr)]
  rw [h.hw.tables.gdtr,hidx]
  spec_run [Is_Null_Segment_Selector => hn, Is_Local_Segment_Selector => hl,
      MonadState.get => Selector.user_get (by exact h.hw.cpl),
      Runtime.readInitialized => Selector.invalid_ldt (by exact h.ldtr),
      Linear_Mem_Read => h.hw.linear word (by decide),
      Is_System_Segment => sysAny (v := 0x00affb000000ffff) (b := false) (by decide +kernel) _ rfl rfl,
      Is_Conforming_Code_Segment => confAny (v := 0x00affb000000ffff) (b := false) (by decide +kernel) _ rfl,
      Is_Data_Segment => dataAny (v := 0x00affb000000ffff) (b := false) (by decide +kernel) _ rfl,
      Segment_Descriptor.Code.partial => codeRun _ _, Segment_Descriptor.R.partial => rRun _ _,
      Segment_Descriptor.DPL.partial => Lar.dplRun _ _, Bit => bitFalse]
  rw [rplBelow 0x00affb000000ffff (by decide) src]
  spec_run [Is_Null_Segment_Selector => hn, Is_Local_Segment_Selector => hl,
      MonadState.get => Selector.user_get (by exact h.hw.cpl),
      Runtime.readInitialized => Selector.invalid_ldt (by exact h.ldtr),
      Linear_Mem_Read => h.hw.linear word (by decide),
      Is_System_Segment => sysAny (v := 0x00affb000000ffff) (b := false) (by decide +kernel) _ rfl rfl,
      Is_Conforming_Code_Segment => confAny (v := 0x00affb000000ffff) (b := false) (by decide +kernel) _ rfl,
      Is_Data_Segment => dataAny (v := 0x00affb000000ffff) (b := false) (by decide +kernel) _ rfl,
      Segment_Descriptor.Code.partial => codeRun _ _, Segment_Descriptor.R.partial => rRun _ _,
      Segment_Descriptor.DPL.partial => Lar.dplRun _ _, Bit => bitFalse]
  all_goals rfl

theorem entry6R (h : Selector.Source inst i t) (src : BitVec 16)
    (hn : Is_Null_Segment_Selector src = .ok false)
    (hl : Is_Local_Segment_Selector src = .ok false)
    (hidx : Segment_Selector.Index src = 6) :
    (Instructions.Operations.VERRW true src).run t =
      (.ok (),flagged (DescriptorRead.afterLinear t) 0) := by
  have within : DescriptorRead.descriptorOffset src + 8 ≤ 64 := by
    rw [Selector.offset,hidx]
    decide
  have word : WordAt t.external.ram (0x1200000#64 + BitVec.ofNat 64 (8 * 6)) 0x01008b2020002068 := by
    have w := Selector.word h.hw.tables.installed h.gap src hn hl within
    have hv : Selector.value src = 0x01008b2020002068 := by
      unfold Selector.value
      rw [hidx]
      first | rfl | decide
    unfold DescriptorRead.gdtAddress at w
    rw [Selector.offset,hidx,hv] at w
    exact w
  unfold Instructions.Operations.VERRW
  spec_run [Is_Null_Segment_Selector => hn, Is_Local_Segment_Selector => hl,
    MonadState.get => get_run _, Runtime.readInitialized => Selector.invalid_ldt (by exact h.ldtr)]
  rw [h.hw.tables.gdtr,hidx]
  spec_run [Is_Null_Segment_Selector => hn, Is_Local_Segment_Selector => hl,
      MonadState.get => Selector.user_get (by exact h.hw.cpl),
      Runtime.readInitialized => Selector.invalid_ldt (by exact h.ldtr),
      Linear_Mem_Read => h.hw.linear word (by decide),
      Is_System_Segment => sysAny (v := 0x01008b2020002068) (b := true) (by decide +kernel) _ rfl rfl,
      Is_Conforming_Code_Segment => confAny (v := 0x01008b2020002068) (b := false) (by decide +kernel) _ rfl,
      Is_Data_Segment => dataAny (v := 0x01008b2020002068) (b := false) (by decide +kernel) _ rfl,
      Segment_Descriptor.Code.partial => codeRun _ _, Segment_Descriptor.R.partial => rRun _ _,
      Segment_Descriptor.DPL.partial => Lar.dplRun _ _, Bit => bitFalse]
  all_goals rfl

theorem entry6W (h : Selector.Source inst i t) (src : BitVec 16)
    (hn : Is_Null_Segment_Selector src = .ok false)
    (hl : Is_Local_Segment_Selector src = .ok false)
    (hidx : Segment_Selector.Index src = 6) :
    (Instructions.Operations.VERRW false src).run t =
      (.ok (),flagged (DescriptorRead.afterLinear t) 0) := by
  have within : DescriptorRead.descriptorOffset src + 8 ≤ 64 := by
    rw [Selector.offset,hidx]
    decide
  have word : WordAt t.external.ram (0x1200000#64 + BitVec.ofNat 64 (8 * 6)) 0x01008b2020002068 := by
    have w := Selector.word h.hw.tables.installed h.gap src hn hl within
    have hv : Selector.value src = 0x01008b2020002068 := by
      unfold Selector.value
      rw [hidx]
      first | rfl | decide
    unfold DescriptorRead.gdtAddress at w
    rw [Selector.offset,hidx,hv] at w
    exact w
  unfold Instructions.Operations.VERRW
  spec_run [Is_Null_Segment_Selector => hn, Is_Local_Segment_Selector => hl,
    MonadState.get => get_run _, Runtime.readInitialized => Selector.invalid_ldt (by exact h.ldtr)]
  rw [h.hw.tables.gdtr,hidx]
  spec_run [Is_Null_Segment_Selector => hn, Is_Local_Segment_Selector => hl,
      MonadState.get => Selector.user_get (by exact h.hw.cpl),
      Runtime.readInitialized => Selector.invalid_ldt (by exact h.ldtr),
      Linear_Mem_Read => h.hw.linear word (by decide),
      Is_System_Segment => sysAny (v := 0x01008b2020002068) (b := true) (by decide +kernel) _ rfl rfl,
      Is_Conforming_Code_Segment => confAny (v := 0x01008b2020002068) (b := false) (by decide +kernel) _ rfl,
      Is_Data_Segment => dataAny (v := 0x01008b2020002068) (b := false) (by decide +kernel) _ rfl,
      Segment_Descriptor.Code.partial => codeRun _ _, Segment_Descriptor.R.partial => rRun _ _,
      Segment_Descriptor.DPL.partial => Lar.dplRun _ _, Bit => bitFalse]
  all_goals rfl

theorem entry7R (h : Selector.Source inst i t) (src : BitVec 16)
    (hn : Is_Null_Segment_Selector src = .ok false)
    (hl : Is_Local_Segment_Selector src = .ok false)
    (hidx : Segment_Selector.Index src = 7) :
    (Instructions.Operations.VERRW true src).run t =
      (.ok (),flagged (DescriptorRead.afterLinear t) 0) := by
  have within : DescriptorRead.descriptorOffset src + 8 ≤ 64 := by
    rw [Selector.offset,hidx]
    decide
  have word : WordAt t.external.ram (0x1200000#64 + BitVec.ofNat 64 (8 * 7)) 0 := by
    have w := Selector.word h.hw.tables.installed h.gap src hn hl within
    have hv : Selector.value src = 0 := by
      unfold Selector.value
      rw [hidx]
      first | rfl | decide
    unfold DescriptorRead.gdtAddress at w
    rw [Selector.offset,hidx,hv] at w
    exact w
  unfold Instructions.Operations.VERRW
  spec_run [Is_Null_Segment_Selector => hn, Is_Local_Segment_Selector => hl,
    MonadState.get => get_run _, Runtime.readInitialized => Selector.invalid_ldt (by exact h.ldtr)]
  rw [h.hw.tables.gdtr,hidx]
  spec_run [Is_Null_Segment_Selector => hn, Is_Local_Segment_Selector => hl,
      MonadState.get => Selector.user_get (by exact h.hw.cpl),
      Runtime.readInitialized => Selector.invalid_ldt (by exact h.ldtr),
      Linear_Mem_Read => h.hw.linear word (by decide),
      Is_System_Segment => sysAny (v := 0) (b := true) (by decide +kernel) _ rfl rfl,
      Is_Conforming_Code_Segment => confAny (v := 0) (b := false) (by decide +kernel) _ rfl,
      Is_Data_Segment => dataAny (v := 0) (b := false) (by decide +kernel) _ rfl,
      Segment_Descriptor.Code.partial => codeRun _ _, Segment_Descriptor.R.partial => rRun _ _,
      Segment_Descriptor.DPL.partial => Lar.dplRun _ _, Bit => bitFalse]
  all_goals rfl

theorem entry7W (h : Selector.Source inst i t) (src : BitVec 16)
    (hn : Is_Null_Segment_Selector src = .ok false)
    (hl : Is_Local_Segment_Selector src = .ok false)
    (hidx : Segment_Selector.Index src = 7) :
    (Instructions.Operations.VERRW false src).run t =
      (.ok (),flagged (DescriptorRead.afterLinear t) 0) := by
  have within : DescriptorRead.descriptorOffset src + 8 ≤ 64 := by
    rw [Selector.offset,hidx]
    decide
  have word : WordAt t.external.ram (0x1200000#64 + BitVec.ofNat 64 (8 * 7)) 0 := by
    have w := Selector.word h.hw.tables.installed h.gap src hn hl within
    have hv : Selector.value src = 0 := by
      unfold Selector.value
      rw [hidx]
      first | rfl | decide
    unfold DescriptorRead.gdtAddress at w
    rw [Selector.offset,hidx,hv] at w
    exact w
  unfold Instructions.Operations.VERRW
  spec_run [Is_Null_Segment_Selector => hn, Is_Local_Segment_Selector => hl,
    MonadState.get => get_run _, Runtime.readInitialized => Selector.invalid_ldt (by exact h.ldtr)]
  rw [h.hw.tables.gdtr,hidx]
  spec_run [Is_Null_Segment_Selector => hn, Is_Local_Segment_Selector => hl,
      MonadState.get => Selector.user_get (by exact h.hw.cpl),
      Runtime.readInitialized => Selector.invalid_ldt (by exact h.ldtr),
      Linear_Mem_Read => h.hw.linear word (by decide),
      Is_System_Segment => sysAny (v := 0) (b := true) (by decide +kernel) _ rfl rfl,
      Is_Conforming_Code_Segment => confAny (v := 0) (b := false) (by decide +kernel) _ rfl,
      Is_Data_Segment => dataAny (v := 0) (b := false) (by decide +kernel) _ rfl,
      Segment_Descriptor.Code.partial => codeRun _ _, Segment_Descriptor.R.partial => rRun _ _,
      Segment_Descriptor.DPL.partial => Lar.dplRun _ _, Bit => bitFalse]
  all_goals rfl

theorem null (h : Selector.Source inst i t) (rd : Bool) (src : BitVec 16)
    (hn : Is_Null_Segment_Selector src = .ok true) :
    (Instructions.Operations.VERRW rd src).run t = (.ok (),flagged t 0) := by
  unfold Instructions.Operations.VERRW
  spec_run [Is_Null_Segment_Selector => hn, MonadState.get => get_run _,
    Runtime.readInitialized => Selector.invalid_ldt (by exact h.ldtr), Bit => bitFalse]
  all_goals rfl

theorem ldt (h : Selector.Source inst i t) (rd : Bool) (src : BitVec 16)
    (hn : Is_Null_Segment_Selector src = .ok false)
    (hl : Is_Local_Segment_Selector src = .ok true) :
    (Instructions.Operations.VERRW rd src).run t = (.ok (),flagged t 0) := by
  unfold Instructions.Operations.VERRW
  spec_run [Is_Null_Segment_Selector => hn, Is_Local_Segment_Selector => hl,
    MonadState.get => get_run _, Runtime.readInitialized => Selector.invalid_ldt (by exact h.ldtr),
    Bit => bitFalse]
  all_goals rfl

theorem outside (h : Selector.Source inst i t) (rd : Bool) (src : BitVec 16)
    (hn : Is_Null_Segment_Selector src = .ok false)
    (hl : Is_Local_Segment_Selector src = .ok false)
    (out : ¬ DescriptorRead.descriptorOffset src + 8 ≤ 64) :
    (Instructions.Operations.VERRW rd src).run t = (.ok (),flagged t 0) := by
  have lim : Runtime.Unsigned t.GDTR.limit = 63 := by
    rw [h.hw.tables.gdtr]
    rfl
  have big : decide (Runtime.Unsigned (Runtime.concatBits (leftSize := 13) (rightSize := 3)
      (Segment_Selector.Index src) (0b000 : Runtime.Bits 3)) + 8 - 1 > (63 : Int)) = true := by
    unfold DescriptorRead.descriptorOffset at out
    unfold Runtime.Unsigned
    exact decide_eq_true (by omega)
  unfold Instructions.Operations.VERRW
  spec_run [Is_Null_Segment_Selector => hn, Is_Local_Segment_Selector => hl,
    MonadState.get => get_run _, Runtime.readInitialized => Selector.invalid_ldt (by exact h.ldtr)]
  rw [lim]
  simp only [big]
  spec_run [MonadState.get => get_run _, Bit => bitFalse]
  all_goals rfl

end Kernel.Proofs.Direct.UserInstr.Verify
