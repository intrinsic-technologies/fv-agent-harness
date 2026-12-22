import Kernel.Proofs.PrepTablesUserInstrStackSelector
import Kernel.Proofs.PrepTablesUserInstrData
import Kernel.Proofs.UserAccessOrdinary

namespace Kernel.Proofs.Direct.UserInstr.Selector
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Statement
open scoped X86.Machine.Hardware

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

structure Source (inst : Bindings) (i : Fin 16) (s : BusCpu) : Prop where
  hw : UserState.Hardware inst i s
  ldtr : s.LDTR = mkNullSeg false
  gap : WordAt s.external.ram 0x1200018 0x00cf13000000ffff

def shift (read : Bool) (s : BusCpu) : BusCpu :=
  if read then DescriptorRead.afterLinear s else s

structure Cache (seg : Segment) (is64 : Bool) : Prop where
  role : Role seg is64
  valid : ValidData seg
  base : Get_Segment_Base seg = .ok 0
  ordinary : UserAccess.Ordinary seg

def fault (code : BitVec 32) : Prefix.Error :=
  .raised (.Exception_Info ⟨GP_Exception,0,code⟩)

variable {seg : Segment} {is64 : Bool} {v : Addr}

theorem Cache.null (role : Role seg is64) (sel : Segment_Selector) :
    Cache {nullDataSegment seg with selector := sel} is64 := by
  refine ⟨⟨role.code,role.stack,role.data⟩,⟨rfl,?_⟩,nullDataSegment_base seg,?_⟩
  · intro h
    cases h
  · exact ⟨(UserAccess.Ordinary.null seg).system,(UserAccess.Ordinary.null seg).task⟩

theorem Cache.loaded (role : Role seg is64) (sel : Segment_Selector) (h : userDescriptor v) :
    Cache (DescriptorRead.loaded seg sel v) is64 := by
  refine ⟨⟨role.code,role.stack,role.data⟩,⟨rfl,fun _ => ⟨v,rfl⟩⟩,?_,?_⟩
  · refine (show Get_Segment_Base (DescriptorRead.loaded seg sel v) =
        Get_Segment_Base (mkBootSeg 0 v 0 true false false false) from rfl).trans ?_
    rcases h with rfl|rfl <;> rfl
  · apply UserAccess.Ordinary.loaded (d := v) rfl rfl
    rcases h with rfl|rfl <;> decide

def stackCache (ss : Segment) : Segment :=
  DescriptorRead.loaded ss 0x23 0x00cff3000000ffff

theorem stack_ordinary (ss : Segment) : UserAccess.Ordinary (stackCache ss) :=
  UserAccess.Ordinary.loaded (d := 0x00cff3000000ffff) rfl rfl (by decide)

variable [inst : Bindings] {i : Fin 16} {s z : BusCpu}

theorem Source.variant (h : Source inst i s) (v : Prefix.Variant i s z) : Source inst i z := by
  have gap := placeholder_variant h.gap v
  obtain ⟨_,_,_,ha,rfl⟩ := v
  refine ⟨h.hw.transfer rfl ?_,h.ldtr,gap⟩
  intro p hp
  apply ha
  rcases hp with slot | ⟨area,other⟩ | tables
  · exact .inl slot
  · refine .inr (.inl ⟨area,?_⟩)
    rintro ⟨j,ne,hj⟩
    exact other j ne hj
  · exact .inr (.inr tables)

theorem data_cases (i : Fin 16) (role : Role seg is64) (sel : Segment_Selector) :
    (∃ b k, ∀ s, Source inst i s → ∀ f,
      (Load_Data_Segment sel seg f false).run s = (.error (fault k),shift b s)) ∨
    (∃ b out, Cache out is64 ∧ ∀ s, Source inst i s → ∀ f,
      (Load_Data_Segment sel seg f false).run s = (.ok out,shift b s)) := by
  rcases null_cases sel with null|nn
  · exact .inr ⟨false,_,Cache.null role sel,fun _ h f => data_null h.hw role f null⟩
  by_cases ok : Allowed sel
  · by_cases good : userDescriptor (value sel)
    · refine .inr ⟨true,_,Cache.loaded role sel good,?_⟩
      intro s h f
      rw [data_loaded h.hw h.gap role f nn ok,dataResult,ite_eq_left good]
      rfl
    · refine .inl ⟨true,errorCode sel,?_⟩
      intro s h f
      rw [data_loaded h.hw h.gap role f nn ok,dataResult,ite_eq_right good]
      rfl
  · exact .inl ⟨false,errorCode sel,fun _ h f => data_rejected h.hw role f h.ldtr nn ok⟩

theorem stack_cases (i : Fin 16) (sel : Segment_Selector) :
    (∃ b k, ∀ s, Source inst i s → s.SS.is_stack = some true → ∀ f,
      (Load_Stack_Segment sel s.SS 3 f true).run s = (.error (fault k),shift b s)) ∨
    (∀ s, Source inst i s → s.SS.is_stack = some true → ∀ f,
      (Load_Stack_Segment sel s.SS 3 f true).run s =
        (.ok (stackCache s.SS),DescriptorRead.afterLinear s)) := by
  rcases null_cases sel with null|nn
  · exact .inl ⟨false,0,fun _ h ss f => stack_null h.hw ss f null⟩
  by_cases ok : Allowed sel
  · by_cases good : Runtime.Unsigned (Segment_Selector.RPL sel) = 3 ∧
        value sel = 0x00cff3000000ffff
    · refine .inr ?_
      intro s h ss f
      rw [stack_loaded h.hw h.gap ss f nn ok,stackResult,ite_eq_left good,good.2,
        stack_selector ok good.2 good.1]
      rfl
    · refine .inl ⟨true,errorCode sel,?_⟩
      intro s h ss f
      rw [stack_loaded h.hw h.gap ss f nn ok,stackResult,ite_eq_right good]
      rfl
  · exact .inl ⟨false,errorCode sel,fun _ h ss f => stack_rejected h.hw ss f h.ldtr nn ok⟩

end Kernel.Proofs.Direct.UserInstr.Selector
