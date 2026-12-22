import Kernel.Proofs.UserInstrGroupFiveFar
import Kernel.Proofs.UserInstrSystemGroupEndbr

namespace Kernel.Proofs.Direct.UserInstr.Lar
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Statement
open scoped X86.Machine.Hardware X86.Runtime.Syntax
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

def failed (t : BusCpu) (w : Int) : BusCpu :=
  {t with RFLAGS := Runtime.setSlice t.RFLAGS 6 1 0, oracle := (t.oracle.take w.toNat).2}

def accepted (t : BusCpu) (w : Int) : BusCpu :=
  {t with RFLAGS := Runtime.setSlice t.RFLAGS 6 1 1,
          oracle := if w = 16 then t.oracle else (t.oracle.take 4).2}

def larValue (v : Addr) (w : Int) (o : Runtime.Oracle) : Runtime.Bits w :=
  let r : Runtime.Bits w := Runtime.assignSlice (Runtime.assignSlice (Runtime.assignSlice
    (Runtime.assignSlice (Runtime.assignSlice 0 0 8 0) 8 4 (v.extractLsb' 40 4)) 12 1
      (v.extractLsb' 44 1)) 13 2 (v.extractLsb' 45 2)) 15 1 (v.extractLsb' 47 1)
  if w > 16 then
    Runtime.assignSlice (Runtime.assignSlice (Runtime.assignSlice (Runtime.assignSlice
      (Runtime.assignSlice (Runtime.assignSlice r 16 4 (o.take 4).1) 20 1 (v.extractLsb' 52 1))
        21 1 (v.extractLsb' 53 1)) 22 1 (v.extractLsb' 54 1)) 23 1 (v.extractLsb' 55 1)) 24 8 0
  else r

def bare (v : Addr) : Segment := DescriptorRead.loaded default 0 v

private theorem fromOption {α : Type} {e : Except (Runtime.Error Empty) α} {v : α}
    (h : e.toOption = some v) : e = .ok v := by
  cases e
  · contradiction
  · exact congrArg Except.ok (Option.some.inj h)

theorem kindOf {v : Addr} {T : Segment_Type} (h : (Get_Segment_Type (bare v)).toOption = some T)
    (seg : Segment) (sel : Segment_Selector) :
    Get_Segment_Type (DescriptorRead.loaded seg sel v) = .ok T :=
  (Branch.typeByDescriptor (t := bare v) rfl).trans (fromOption h)

theorem sysOf {v : Addr} {b : Bool} (h : (Is_System_Segment (bare v)).toOption = some b)
    (seg : Segment) (sel : Segment_Selector) :
    Is_System_Segment (DescriptorRead.loaded seg sel v) = .ok b := by
  have e : Is_System_Segment (DescriptorRead.loaded seg sel v) = Is_System_Segment (bare v) := rfl
  exact e.trans (fromOption h)

theorem confOf {v : Addr} {b : Bool} (h : (Is_Conforming_Code_Segment (bare v)).toOption = some b)
    (seg : Segment) (sel : Segment_Selector) :
    Is_Conforming_Code_Segment (DescriptorRead.loaded seg sel v) = .ok b := by
  have e : Is_Conforming_Code_Segment (DescriptorRead.loaded seg sel v) =
      Is_Conforming_Code_Segment (bare v) := rfl
  exact e.trans (fromOption h)

variable (v : Addr) (s : BusCpu)

theorem typeRun : (Segment_Descriptor.«Type».partial (Runtime.InitializedBits.ofValue v) :
    Walk.Action (Runtime.Bits 4)).run s = (.ok (v.extractLsb' 40 4),s) := by
  simp only [Segment_Descriptor.«Type».partial,readSlice_ofValue]
  rfl

theorem sRun : (Segment_Descriptor.S.partial (Runtime.InitializedBits.ofValue v) :
    Walk.Action Runtime.Bit).run s = (.ok (v.extractLsb' 44 1),s) := by
  simp only [Segment_Descriptor.S.partial,readSlice_ofValue]
  rfl

theorem dplRun : (Segment_Descriptor.DPL.partial (Runtime.InitializedBits.ofValue v) :
    Walk.Action (Runtime.Bits 2)).run s = (.ok (v.extractLsb' 45 2),s) := by
  simp only [Segment_Descriptor.DPL.partial,readSlice_ofValue]
  rfl

theorem pRun : (Segment_Descriptor.P.partial (Runtime.InitializedBits.ofValue v) :
    Walk.Action Runtime.Bit).run s = (.ok (v.extractLsb' 47 1),s) := by
  simp only [Segment_Descriptor.P.partial,readSlice_ofValue]
  rfl

theorem avlRun : (Segment_Descriptor.AVL.partial (Runtime.InitializedBits.ofValue v) :
    Walk.Action Runtime.Bit).run s = (.ok (v.extractLsb' 52 1),s) := by
  simp only [Segment_Descriptor.AVL.partial,readSlice_ofValue]
  rfl

theorem lRun : (Segment_Descriptor.L.partial (Runtime.InitializedBits.ofValue v) :
    Walk.Action Runtime.Bit).run s = (.ok (v.extractLsb' 53 1),s) := by
  simp only [Segment_Descriptor.L.partial,readSlice_ofValue]
  rfl

theorem dRun : (Segment_Descriptor.D.partial (Runtime.InitializedBits.ofValue v) :
    Walk.Action Runtime.Bit).run s = (.ok (v.extractLsb' 54 1),s) := by
  simp only [Segment_Descriptor.D.partial,readSlice_ofValue]
  rfl

theorem gRun : (Segment_Descriptor.G.partial (Runtime.InitializedBits.ofValue v) :
    Walk.Action Runtime.Bit).run s = (.ok (v.extractLsb' 55 1),s) := by
  simp only [Segment_Descriptor.G.partial,readSlice_ofValue]
  rfl

variable {v s}

theorem rplHigh (v : Addr) (hv : (BitVec.extractLsb' 45 2 v).toNat = 3) (sel : Segment_Selector) :
    decide (Runtime.Unsigned (BitVec.extractLsb' 45 2 v) <
      Runtime.Unsigned (Segment_Selector.RPL sel)) = false := by
  have h : (Segment_Selector.RPL sel).toNat < 4 := (Segment_Selector.RPL sel).isLt
  exact decide_eq_false (by unfold Runtime.Unsigned; rw [hv]; omega)

variable [inst : Bindings] {i : Fin 16} {t : BusCpu} {w w' : Int}

theorem null (hw : w = 16 ∨ w = 32 ∨ w = 64)
    (hw' : w' = w ∨ w' = 16) (src : Runtime.Bits w')
    (hn : Is_Null_Segment_Selector (src[0 +: 16]) = .ok true) :
    ∃ r, (Instructions.Operations.LAR w w' src).run t = (.ok (r,false),failed t w) := by
  rcases hw' with rfl | rfl <;> rcases hw with rfl | rfl | rfl
  all_goals
    refine ⟨?_,?_⟩
    rotate_left
    unfold Instructions.Operations.LAR
    spec_run [Is_Null_Segment_Selector => hn]

theorem kernelCode (hw : w = 16 ∨ w = 32 ∨ w = 64)
    (hw' : w' = w ∨ w' = 16) (src : Runtime.Bits w')
    (h : Selector.Source inst i t)
    (hn : Is_Null_Segment_Selector (src[0 +: 16]) = .ok false)
    (hl : Is_Local_Segment_Selector (src[0 +: 16]) = .ok false)
    (hidx : Segment_Selector.Index (src[0 +: 16]) = 1) :
    ∃ r, (Instructions.Operations.LAR w w' src).run t =
      (.ok (r,false),failed (DescriptorRead.afterLinear t) w) := by
  have within : DescriptorRead.descriptorOffset (src[0 +: 16]) + 8 ≤ 64 := by
    rw [Selector.offset,hidx]
    decide
  have load (seg : Segment) : (Load_Segment_Descriptor (src[0 +: 16]) seg false).run t =
      (.ok (DescriptorRead.loaded seg (src[0 +: 16]) 0x00af9b000000ffff),
        DescriptorRead.afterLinear t) := by
    have hv : Selector.value (src[0 +: 16]) = 0x00af9b000000ffff := by
      unfold Selector.value
      rw [hidx]
      rfl
    rw [← hv]
    exact Selector.load h.hw h.gap _ seg hn hl within
  rcases hw' with rfl | rfl <;> rcases hw with rfl | rfl | rfl
  all_goals
    refine ⟨?_,?_⟩
    rotate_left
    unfold Instructions.Operations.LAR
    spec_run [Is_Null_Segment_Selector => hn, Is_Local_Segment_Selector => hl,
      MonadState.get => get_run _]
    rw [h.hw.tables.gdtr,hidx]
    spec_run [Load_Segment_Descriptor => load _,
      MonadState.get => Selector.user_get (by exact h.hw.cpl),
      Get_Segment_Type => kindOf (T := .Non_Conforming_Code_Segment) (by decide +kernel) _ _,
      Is_System_Segment => sysOf (b := false) (by decide +kernel) _ _,
      Is_Conforming_Code_Segment => confOf (b := false) (by decide +kernel) _ _,
      Segment_Descriptor.DPL.partial => dplRun _ _]

theorem userCode (hw : w = 16 ∨ w = 32 ∨ w = 64)
    (hw' : w' = w ∨ w' = 16) (src : Runtime.Bits w')
    (h : Selector.Source inst i t)
    (hn : Is_Null_Segment_Selector (src[0 +: 16]) = .ok false)
    (hl : Is_Local_Segment_Selector (src[0 +: 16]) = .ok false)
    (hidx : Segment_Selector.Index (src[0 +: 16]) = 5) :
    (Instructions.Operations.LAR w w' src).run t =
      (.ok (larValue 0x00affb000000ffff w (DescriptorRead.afterLinear t).oracle,true),
        accepted (DescriptorRead.afterLinear t) w) := by
  have within : DescriptorRead.descriptorOffset (src[0 +: 16]) + 8 ≤ 64 := by
    rw [Selector.offset,hidx]
    decide
  have load (seg : Segment) : (Load_Segment_Descriptor (src[0 +: 16]) seg false).run t =
      (.ok (DescriptorRead.loaded seg (src[0 +: 16]) 0x00affb000000ffff),
        DescriptorRead.afterLinear t) := by
    have hv : Selector.value (src[0 +: 16]) = 0x00affb000000ffff := by
      unfold Selector.value
      rw [hidx]
      rfl
    rw [← hv]
    exact Selector.load h.hw h.gap _ seg hn hl within
  rcases hw' with rfl | rfl <;> rcases hw with rfl | rfl | rfl
  all_goals
    unfold Instructions.Operations.LAR
    spec_run [Is_Null_Segment_Selector => hn, Is_Local_Segment_Selector => hl,
      MonadState.get => get_run _]
    rw [h.hw.tables.gdtr,hidx]
    spec_run [Load_Segment_Descriptor => load _,
      MonadState.get => Selector.user_get (by exact h.hw.cpl),
      Get_Segment_Type => kindOf (T := .Non_Conforming_Code_Segment) (by decide +kernel) _ _,
      Is_System_Segment => sysOf (b := false) (by decide +kernel) _ _,
      Is_Conforming_Code_Segment => confOf (b := false) (by decide +kernel) _ _,
      Segment_Descriptor.DPL.partial => dplRun _ _,
      Segment_Descriptor.«Type».partial => typeRun _ _,
      Segment_Descriptor.S.partial => sRun _ _,
      Segment_Descriptor.P.partial => pRun _ _,
      Segment_Descriptor.AVL.partial => avlRun _ _,
      Segment_Descriptor.L.partial => lRun _ _,
      Segment_Descriptor.D.partial => dRun _ _,
      Segment_Descriptor.G.partial => gRun _ _]
    rw [rplHigh 0x00affb000000ffff (by decide) (src[0 +: 16])]
    spec_run [Load_Segment_Descriptor => load _,
      MonadState.get => Selector.user_get (by exact h.hw.cpl),
      Get_Segment_Type => kindOf (T := .Non_Conforming_Code_Segment) (by decide +kernel) _ _,
      Is_System_Segment => sysOf (b := false) (by decide +kernel) _ _,
      Is_Conforming_Code_Segment => confOf (b := false) (by decide +kernel) _ _,
      Segment_Descriptor.DPL.partial => dplRun _ _,
      Segment_Descriptor.«Type».partial => typeRun _ _,
      Segment_Descriptor.S.partial => sRun _ _,
      Segment_Descriptor.P.partial => pRun _ _,
      Segment_Descriptor.AVL.partial => avlRun _ _,
      Segment_Descriptor.L.partial => lRun _ _,
      Segment_Descriptor.D.partial => dRun _ _,
      Segment_Descriptor.G.partial => gRun _ _]
    all_goals rfl

theorem kernelData (hw : w = 16 ∨ w = 32 ∨ w = 64)
    (hw' : w' = w ∨ w' = 16) (src : Runtime.Bits w')
    (h : Selector.Source inst i t)
    (hn : Is_Null_Segment_Selector (src[0 +: 16]) = .ok false)
    (hl : Is_Local_Segment_Selector (src[0 +: 16]) = .ok false)
    (hidx : Segment_Selector.Index (src[0 +: 16]) = 2) :
    ∃ r, (Instructions.Operations.LAR w w' src).run t =
      (.ok (r,false),failed (DescriptorRead.afterLinear t) w) := by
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
    unfold Instructions.Operations.LAR
    spec_run [Is_Null_Segment_Selector => hn, Is_Local_Segment_Selector => hl,
      MonadState.get => get_run _]
    rw [h.hw.tables.gdtr,hidx]
    spec_run [Load_Segment_Descriptor => load _,
      MonadState.get => Selector.user_get (by exact h.hw.cpl),
      Current_Mode => currentMode_run _
        (by exact (Walk.supported h.hw.machine.cr0).toProtectedModePaging)
        (by exact h.hw.machine.lma),
      Get_Segment_Type => kindOf (T := .Data_Segment) (by decide +kernel) _ _,
      Is_System_Segment => sysOf (b := false) (by decide +kernel) _ _,
      Is_Conforming_Code_Segment => confOf (b := false) (by decide +kernel) _ _,
      Segment_Descriptor.DPL.partial => dplRun _ _,
      Segment_Descriptor.«Type».partial => typeRun _ _,
      Segment_Descriptor.S.partial => sRun _ _,
      Segment_Descriptor.P.partial => pRun _ _,
      Segment_Descriptor.AVL.partial => avlRun _ _,
      Segment_Descriptor.L.partial => lRun _ _,
      Segment_Descriptor.D.partial => dRun _ _,
      Segment_Descriptor.G.partial => gRun _ _]

theorem absentData (hw : w = 16 ∨ w = 32 ∨ w = 64)
    (hw' : w' = w ∨ w' = 16) (src : Runtime.Bits w')
    (h : Selector.Source inst i t)
    (hn : Is_Null_Segment_Selector (src[0 +: 16]) = .ok false)
    (hl : Is_Local_Segment_Selector (src[0 +: 16]) = .ok false)
    (hidx : Segment_Selector.Index (src[0 +: 16]) = 3) :
    ∃ r, (Instructions.Operations.LAR w w' src).run t =
      (.ok (r,false),failed (DescriptorRead.afterLinear t) w) := by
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
    unfold Instructions.Operations.LAR
    spec_run [Is_Null_Segment_Selector => hn, Is_Local_Segment_Selector => hl,
      MonadState.get => get_run _]
    rw [h.hw.tables.gdtr,hidx]
    spec_run [Load_Segment_Descriptor => load _,
      MonadState.get => Selector.user_get (by exact h.hw.cpl),
      Current_Mode => currentMode_run _
        (by exact (Walk.supported h.hw.machine.cr0).toProtectedModePaging)
        (by exact h.hw.machine.lma),
      Get_Segment_Type => kindOf (T := .Data_Segment) (by decide +kernel) _ _,
      Is_System_Segment => sysOf (b := false) (by decide +kernel) _ _,
      Is_Conforming_Code_Segment => confOf (b := false) (by decide +kernel) _ _,
      Segment_Descriptor.DPL.partial => dplRun _ _,
      Segment_Descriptor.«Type».partial => typeRun _ _,
      Segment_Descriptor.S.partial => sRun _ _,
      Segment_Descriptor.P.partial => pRun _ _,
      Segment_Descriptor.AVL.partial => avlRun _ _,
      Segment_Descriptor.L.partial => lRun _ _,
      Segment_Descriptor.D.partial => dRun _ _,
      Segment_Descriptor.G.partial => gRun _ _]

theorem userData (hw : w = 16 ∨ w = 32 ∨ w = 64)
    (hw' : w' = w ∨ w' = 16) (src : Runtime.Bits w')
    (h : Selector.Source inst i t)
    (hn : Is_Null_Segment_Selector (src[0 +: 16]) = .ok false)
    (hl : Is_Local_Segment_Selector (src[0 +: 16]) = .ok false)
    (hidx : Segment_Selector.Index (src[0 +: 16]) = 4) :
    (Instructions.Operations.LAR w w' src).run t =
      (.ok (larValue 0x00cff3000000ffff w (DescriptorRead.afterLinear t).oracle,true),
        accepted (DescriptorRead.afterLinear t) w) := by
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
    unfold Instructions.Operations.LAR
    spec_run [Is_Null_Segment_Selector => hn, Is_Local_Segment_Selector => hl,
      MonadState.get => get_run _]
    rw [h.hw.tables.gdtr,hidx]
    spec_run [Load_Segment_Descriptor => load _,
      MonadState.get => Selector.user_get (by exact h.hw.cpl),
      Current_Mode => currentMode_run _
        (by exact (Walk.supported h.hw.machine.cr0).toProtectedModePaging)
        (by exact h.hw.machine.lma),
      Get_Segment_Type => kindOf (T := .Data_Segment) (by decide +kernel) _ _,
      Is_System_Segment => sysOf (b := false) (by decide +kernel) _ _,
      Is_Conforming_Code_Segment => confOf (b := false) (by decide +kernel) _ _,
      Segment_Descriptor.DPL.partial => dplRun _ _,
      Segment_Descriptor.«Type».partial => typeRun _ _,
      Segment_Descriptor.S.partial => sRun _ _,
      Segment_Descriptor.P.partial => pRun _ _,
      Segment_Descriptor.AVL.partial => avlRun _ _,
      Segment_Descriptor.L.partial => lRun _ _,
      Segment_Descriptor.D.partial => dRun _ _,
      Segment_Descriptor.G.partial => gRun _ _]
    rw [rplHigh 0x00cff3000000ffff (by decide) (src[0 +: 16])]
    spec_run [Load_Segment_Descriptor => load _,
      MonadState.get => Selector.user_get (by exact h.hw.cpl),
      Current_Mode => currentMode_run _
        (by exact (Walk.supported h.hw.machine.cr0).toProtectedModePaging)
        (by exact h.hw.machine.lma),
      Get_Segment_Type => kindOf (T := .Data_Segment) (by decide +kernel) _ _,
      Is_System_Segment => sysOf (b := false) (by decide +kernel) _ _,
      Is_Conforming_Code_Segment => confOf (b := false) (by decide +kernel) _ _,
      Segment_Descriptor.DPL.partial => dplRun _ _,
      Segment_Descriptor.«Type».partial => typeRun _ _,
      Segment_Descriptor.S.partial => sRun _ _,
      Segment_Descriptor.P.partial => pRun _ _,
      Segment_Descriptor.AVL.partial => avlRun _ _,
      Segment_Descriptor.L.partial => lRun _ _,
      Segment_Descriptor.D.partial => dRun _ _,
      Segment_Descriptor.G.partial => gRun _ _]
    all_goals rfl

theorem busyTask (hw : w = 16 ∨ w = 32 ∨ w = 64)
    (hw' : w' = w ∨ w' = 16) (src : Runtime.Bits w')
    (h : Selector.Source inst i t)
    (hn : Is_Null_Segment_Selector (src[0 +: 16]) = .ok false)
    (hl : Is_Local_Segment_Selector (src[0 +: 16]) = .ok false)
    (hidx : Segment_Selector.Index (src[0 +: 16]) = 6) :
    ∃ r, (Instructions.Operations.LAR w w' src).run t =
      (.ok (r,false),failed (DescriptorRead.afterLinear t) w) := by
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
  rcases hw' with rfl | rfl <;> rcases hw with rfl | rfl | rfl
  all_goals
    refine ⟨?_,?_⟩
    rotate_left
    unfold Instructions.Operations.LAR
    spec_run [Is_Null_Segment_Selector => hn, Is_Local_Segment_Selector => hl,
      MonadState.get => get_run _]
    rw [h.hw.tables.gdtr,hidx]
    spec_run [Load_Segment_Descriptor => load _,
      MonadState.get => Selector.user_get (by exact h.hw.cpl),
      Current_Mode => currentMode_run _
        (by exact (Walk.supported h.hw.machine.cr0).toProtectedModePaging)
        (by exact h.hw.machine.lma),
      Get_Segment_Type => kindOf (T := .System_TSS_Busy) (by decide +kernel) _ _,
      Is_System_Segment => sysOf (b := true) (by decide +kernel) _ _,
      Is_Conforming_Code_Segment => confOf (b := false) (by decide +kernel) _ _,
      Segment_Descriptor.DPL.partial => dplRun _ _,
      Segment_Descriptor.«Type».partial => typeRun _ _,
      Segment_Descriptor.S.partial => sRun _ _,
      Segment_Descriptor.P.partial => pRun _ _,
      Segment_Descriptor.AVL.partial => avlRun _ _,
      Segment_Descriptor.L.partial => lRun _ _,
      Segment_Descriptor.D.partial => dRun _ _,
      Segment_Descriptor.G.partial => gRun _ _]

theorem reservedZero (hw : w = 16 ∨ w = 32 ∨ w = 64)
    (hw' : w' = w ∨ w' = 16) (src : Runtime.Bits w')
    (h : Selector.Source inst i t)
    (hn : Is_Null_Segment_Selector (src[0 +: 16]) = .ok false)
    (hl : Is_Local_Segment_Selector (src[0 +: 16]) = .ok false)
    (hidx : Segment_Selector.Index (src[0 +: 16]) = 7) :
    ∃ r, (Instructions.Operations.LAR w w' src).run t =
      (.ok (r,false),failed (DescriptorRead.afterLinear t) w) := by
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
    unfold Instructions.Operations.LAR
    spec_run [Is_Null_Segment_Selector => hn, Is_Local_Segment_Selector => hl,
      MonadState.get => get_run _]
    rw [h.hw.tables.gdtr,hidx]
    spec_run [Load_Segment_Descriptor => load _,
      MonadState.get => Selector.user_get (by exact h.hw.cpl),
      Current_Mode => currentMode_run _
        (by exact (Walk.supported h.hw.machine.cr0).toProtectedModePaging)
        (by exact h.hw.machine.lma),
      Get_Segment_Type => kindOf (T := .System_Reserved_Zero) (by decide +kernel) _ _,
      Is_System_Segment => sysOf (b := true) (by decide +kernel) _ _,
      Is_Conforming_Code_Segment => confOf (b := false) (by decide +kernel) _ _,
      Segment_Descriptor.DPL.partial => dplRun _ _,
      Segment_Descriptor.«Type».partial => typeRun _ _,
      Segment_Descriptor.S.partial => sRun _ _,
      Segment_Descriptor.P.partial => pRun _ _,
      Segment_Descriptor.AVL.partial => avlRun _ _,
      Segment_Descriptor.L.partial => lRun _ _,
      Segment_Descriptor.D.partial => dRun _ _,
      Segment_Descriptor.G.partial => gRun _ _]

theorem outside (hw : w = 16 ∨ w = 32 ∨ w = 64)
    (hw' : w' = w ∨ w' = 16) (src : Runtime.Bits w')
    (h : Selector.Source inst i t)
    (hn : Is_Null_Segment_Selector (src[0 +: 16]) = .ok false)
    (hl : Is_Local_Segment_Selector (src[0 +: 16]) = .ok false)
    (out : ¬ DescriptorRead.descriptorOffset (src[0 +: 16]) + 8 ≤ 64) :
    ∃ r, (Instructions.Operations.LAR w w' src).run t = (.ok (r,false),failed t w) := by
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
    unfold Instructions.Operations.LAR
    spec_run [Is_Null_Segment_Selector => hn, Is_Local_Segment_Selector => hl,
      MonadState.get => get_run _]
    rw [lim]
    simp only [big]
    spec_run [MonadState.get => get_run _]
    all_goals rfl

theorem ldt (hw : w = 16 ∨ w = 32 ∨ w = 64)
    (hw' : w' = w ∨ w' = 16) (src : Runtime.Bits w')
    (h : Selector.Source inst i t)
    (hn : Is_Null_Segment_Selector (src[0 +: 16]) = .ok false)
    (hl : Is_Local_Segment_Selector (src[0 +: 16]) = .ok true) :
    ∃ r, (Instructions.Operations.LAR w w' src).run t = (.ok (r,false),failed t w) := by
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
    unfold Instructions.Operations.LAR
    spec_run [Is_Null_Segment_Selector => hn, Is_Local_Segment_Selector => hl,
      MonadState.get => get_run _, Get_Segment_Base => base, Get_Segment_Limit => limit]
    simp only [big]
    spec_run [MonadState.get => get_run _]
    all_goals rfl

end Kernel.Proofs.Direct.UserInstr.Lar
