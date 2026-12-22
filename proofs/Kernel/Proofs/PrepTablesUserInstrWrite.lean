import Kernel.Proofs.PrepTablesUserInstrOutcome

namespace Kernel.Proofs.Direct.UserInstr.Selector
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Statement
open scoped X86.Machine.Hardware

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

inductive Change where
  | es (seg : Segment) (valid : Cache seg false)
  | ss
  | ds (seg : Segment) (valid : Cache seg false)
  | fs (seg : Segment) (valid : Cache seg true)
  | gs (seg : Segment) (valid : Cache seg true)

def Change.apply (x : Change) (s : BusCpu) : BusCpu :=
  match x with
  | .es seg _ => {s with ES := seg}
  | .ss => {s with SS := stackCache s.SS, Event_Blocked :=
      {s.Event_Blocked with MOVSS_BLOCKING := !s.Event_Blocked.MOVSS_BLOCKING}}
  | .ds seg _ => {s with DS := seg}
  | .fs seg _ => {s with FS := seg}
  | .gs seg _ => {s with GS := seg}

variable {s z : BusCpu} {i : Fin 16} {reg : BitVec 3}

theorem Change.segments (x : Change) (h : Segments s) : Segments (x.apply s) := by
  cases x with
  | es _ c => exact ⟨h.ds,c.valid,h.fs,h.gs,h.fsBase,h.gsBase,h.dsRole,c.role,h.fsRole,h.gsRole⟩
  | ss => exact h.transfer rfl rfl rfl rfl
  | ds _ c => exact ⟨c.valid,h.es,h.fs,h.gs,h.fsBase,h.gsBase,c.role,h.esRole,h.fsRole,h.gsRole⟩
  | fs _ c => exact ⟨h.ds,h.es,c.valid,h.gs,⟨0,c.base⟩,h.gsBase,h.dsRole,h.esRole,c.role,h.gsRole⟩
  | gs _ c => exact ⟨h.ds,h.es,h.fs,c.valid,h.fsBase,⟨0,c.base⟩,h.dsRole,h.esRole,h.fsRole,c.role⟩

theorem Change.ordinary (x : Change) (h : UserAccess.OrdinaryData s) :
    UserAccess.OrdinaryData (x.apply s) := by
  cases x with
  | es _ c => exact ⟨h.ds,c.ordinary,h.fs,h.gs⟩
  | ss => exact ⟨h.ds,h.es,h.fs,h.gs⟩
  | ds _ c => exact ⟨c.ordinary,h.es,h.fs,h.gs⟩
  | fs _ c => exact ⟨h.ds,h.es,c.ordinary,h.gs⟩
  | gs _ c => exact ⟨h.ds,h.es,h.fs,c.ordinary⟩

theorem Change.stack (x : Change) (h : UserAccess.Ordinary s.SS) :
    UserAccess.Ordinary (x.apply s).SS := by
  cases x <;> first | exact h | exact stack_ordinary _

theorem Change.fields (x : Change) (h : UserFields s) : UserFields (x.apply s) := by
  cases x
  all_goals
    first
    | exact ⟨h.ss,h.stack,h.descriptor,h.high,h.iopl,h.vm,h.sti,h.concurrent⟩
    | exact ⟨rfl,h.stack,rfl,rfl,h.iopl,h.vm,h.sti,h.concurrent⟩

theorem write_indices (h : Is_Valid_Segment_Index reg true = .ok true) :
    reg = 0 ∨ reg = 2 ∨ reg = 3 ∨ reg = 4 ∨ reg = 5 := by
  have all : ∀ x : BitVec 3, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨
      x = 5 ∨ x = 6 ∨ x = 7 := by decide
  rcases all reg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    first | decide | cases h

variable [inst : Bindings]

def Written (i : Fin 16) (s : BusCpu) (reg : BitVec 3) (sel : Segment_Selector) : Prop :=
  (∃ b k, ∀ z, Prefix.Variant i s z →
    (Write_Segment reg sel).run z = (.error (fault k),shift b z)) ∨
  (∃ b, ∃ x : Change, ∀ z, Prefix.Variant i s z →
    (Write_Segment reg sel).run z = (.ok (),x.apply (shift b z)))

theorem write_stack (h : Source inst i s) (stack : s.SS.is_stack = some true)
    (sel : Segment_Selector) : Written i s 2 sel := by
  rcases stack_cases (inst := inst) i sel with ⟨b,k,bad⟩|good
  · refine .inl ⟨b,k,?_⟩
    intro z v
    have src := h.variant v
    have ss : z.SS.is_stack = some true := by obtain ⟨_,_,_,_,rfl⟩ := v; exact stack
    unfold Write_Segment
    spec_bind_with (get_run z)
    spec_bind_with (user_get src.hw.cpl)
    spec_bind_with (get_run z)
    exact specM_bind_run_error _ _ (bad z src ss _)
  · refine .inr ⟨true,.ss,?_⟩
    intro z v
    have src := h.variant v
    have ss : z.SS.is_stack = some true := by obtain ⟨_,_,_,_,rfl⟩ := v; exact stack
    unfold Write_Segment
    spec_bind_with (get_run z)
    spec_bind_with (user_get src.hw.cpl)
    spec_bind_with (get_run z)
    spec_bind_with (good z src ss z.RFLAGS)
    rfl

theorem write_es (h : Source inst i s) (tags : Segments s) (sel : Segment_Selector) :
    Written i s 0 sel := by
  rcases data_cases (inst := inst) i tags.esRole sel with ⟨b,k,bad⟩|⟨b,out,cache,good⟩
  · refine .inl ⟨b,k,?_⟩
    intro z v
    have src := h.variant v
    obtain ⟨_,_,_,_,rfl⟩ := v
    unfold Write_Segment
    iterate 2 spec_bind_rfl
    exact specM_bind_run_error _ _ (bad _ src _)
  · refine .inr ⟨b,.es out cache,?_⟩
    intro z v
    have src := h.variant v
    obtain ⟨_,_,_,_,rfl⟩ := v
    unfold Write_Segment
    iterate 2 spec_bind_rfl
    spec_bind_with (good _ src s.RFLAGS)
    rfl

theorem write_ds (h : Source inst i s) (tags : Segments s) (sel : Segment_Selector) :
    Written i s 3 sel := by
  rcases data_cases (inst := inst) i tags.dsRole sel with ⟨b,k,bad⟩|⟨b,out,cache,good⟩
  · refine .inl ⟨b,k,?_⟩
    intro z v
    have src := h.variant v
    obtain ⟨_,_,_,_,rfl⟩ := v
    unfold Write_Segment
    iterate 2 spec_bind_rfl
    exact specM_bind_run_error _ _ (bad _ src _)
  · refine .inr ⟨b,.ds out cache,?_⟩
    intro z v
    have src := h.variant v
    obtain ⟨_,_,_,_,rfl⟩ := v
    unfold Write_Segment
    iterate 2 spec_bind_rfl
    spec_bind_with (good _ src s.RFLAGS)
    rfl

theorem write_fs (h : Source inst i s) (tags : Segments s) (sel : Segment_Selector) :
    Written i s 4 sel := by
  rcases data_cases (inst := inst) i tags.fsRole sel with ⟨b,k,bad⟩|⟨b,out,cache,good⟩
  · refine .inl ⟨b,k,?_⟩
    intro z v
    have src := h.variant v
    obtain ⟨_,_,_,_,rfl⟩ := v
    unfold Write_Segment
    iterate 2 spec_bind_rfl
    exact specM_bind_run_error _ _ (bad _ src _)
  · refine .inr ⟨b,.fs out cache,?_⟩
    intro z v
    have src := h.variant v
    obtain ⟨_,_,_,_,rfl⟩ := v
    unfold Write_Segment
    iterate 2 spec_bind_rfl
    spec_bind_with (good _ src s.RFLAGS)
    rfl

theorem write_gs (h : Source inst i s) (tags : Segments s) (sel : Segment_Selector) :
    Written i s 5 sel := by
  rcases data_cases (inst := inst) i tags.gsRole sel with ⟨b,k,bad⟩|⟨b,out,cache,good⟩
  · refine .inl ⟨b,k,?_⟩
    intro z v
    have src := h.variant v
    obtain ⟨_,_,_,_,rfl⟩ := v
    unfold Write_Segment
    iterate 2 spec_bind_rfl
    exact specM_bind_run_error _ _ (bad _ src _)
  · refine .inr ⟨b,.gs out cache,?_⟩
    intro z v
    have src := h.variant v
    obtain ⟨_,_,_,_,rfl⟩ := v
    unfold Write_Segment
    iterate 2 spec_bind_rfl
    spec_bind_with (good _ src s.RFLAGS)
    rfl

theorem write (h : Source inst i s) (tags : Segments s) (stack : s.SS.is_stack = some true)
    (valid : Is_Valid_Segment_Index reg true = .ok true) (sel : Segment_Selector) :
    Written i s reg sel := by
  rcases write_indices valid with rfl|rfl|rfl|rfl|rfl
  · exact write_es h tags sel
  · exact write_stack h stack sel
  · exact write_ds h tags sel
  · exact write_fs h tags sel
  · exact write_gs h tags sel

end Kernel.Proofs.Direct.UserInstr.Selector
