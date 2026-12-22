import Harness.Proofs.BusWalk

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.Low
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Harness.Proofs.KernelSupport.Paging Harness.Proofs.KernelSupport.LifterPaging Harness.Proofs.KernelSupport.KernelRamModel
open scoped X86.Runtime.Syntax

private theorem bus_wideTranslate_dispatch [Bindings] (s : Cpu) (l : Address_Translation)
    (access : Memory_Access_Type) (tr : Translation) (cr4 : Prelude.SupportedIntegerCR4 s.CR4)
    (lme : s.IA32_EFER.LME = 1) (shadow : l.is_shadow_stack_access = false)
    (walked : (Translate_With_4Level_Paging l access).run s = (.ok tr,s)) :
    (Translate l access).run s = (do
      Check_Access_Rights_Permission tr l access
      let mut t := tr
      if ← Is_EPT_Enabled then t ← EPT.Translate t access false .Paging_Level_Unknown
      let mt ← Runtime.liftNoSourceException (Get_Memory_Type t.physical_address t.page_pat_pcd_pwt)
      return { t with memory_type := mt }).run s := by
  have pae : (X86.CR4.PAE : Runtime.SpecM X86.Exception Cpu _).run s = (.ok 1,s) := by
    rw [cr4PAE_run, supportedIntegerCR4_extractLsb_pae cr4]
  have la57 : (X86.CR4.LA57 : Runtime.SpecM X86.Exception Cpu _).run s = (.ok 0,s) := by
    change (Except.ok (s.CR4.extractLsb' 12 1),s) = _
    rw [supportedIntegerCR4_extractLsb_la57 cr4]
  unfold Translate
  spec_bind_with pae
  spec_bind_with (show (get : Runtime.SpecM X86.Exception Cpu Cpu).run s = (.ok s,s) from rfl)
  rw [lme]
  spec_bind_with la57
  spec_bind_with walked
  rw [shadow]
  rfl

theorem bus_wideTranslateSupervisor [b : Bindings] (s : Cpu) (l : Address_Translation)
    (access : Memory_Access_Type) (p : Path) (mem : p.InRam (visible s.external) s.CR3 l.linear_address)
    (ready : p.Ready) (smrr : Prelude.SMRRUnblocked b s) (cr4 : Prelude.SupportedIntegerCR4 s.CR4)
    (pks : s.CR4.PKS = 0) (n : Nat) (maxPA : b.processor.config.Max_Physical_Address = (n : Int))
    (ge : 32 ≤ n) (le : n ≤ 52)
    (low4 : p.pml4e.extractLsb' n (52 - n) = 0) (low3 : p.pdpte.extractLsb' n (52 - n) = 0)
    (low2 : p.pde.extractLsb' n (52 - n) = 0) (low1 : p.pte.extractLsb' n (52 - n) = 0)
    (cet : ∃ bit, Prelude.ReportsCPUFeature b.processor s CPUID_CET_SS_Encoding bit)
    (shadow : l.is_shadow_stack_access = false) (lme : s.IA32_EFER.LME = 1)
    (sup : (l.translation_cpl == 3 && !l.is_implicit_supervisor_mode_access) = false)
    (kernel : (p.translation l).is_user_mode_address = false)
    (writable : access = .Memory_Write ∨ access = .Memory_Read_Modify_Write →
      (p.translation l).is_write_allowed = true)
    (mt : Memory_Type) (hmt : (Get_Memory_Type (physical p.pte l.linear_address)
      (p.translation l).page_pat_pcd_pwt).run s = (.ok mt,s)) :
    (Translate l access).run s = (.ok { p.translation l with memory_type := mt },s) := by
  have allow : (Check_Access_Rights_Permission (p.translation l) l access).run s = (.ok (),s) := by
    generalize eq : p.translation l = tr at writable kernel ⊢
    have xd : tr.is_execute_disabled = false := by rw [← eq]; rfl
    have hum : Is_User_Mode_Access l = .ok false := by
      unfold Is_User_Mode_Access
      first
        | (rw [show (l.translation_cpl == 3 and not l.is_implicit_supervisor_mode_access) = false from sup]; rfl)
        | (simp only [HAnd.hAnd, AndOp.and, strictAnd] at sup ⊢; rw [sup]; rfl)
        | (simp [sup])
    cases access <;>
      by_cases wp : s.CR0.extractLsb' 16 1 = 0#1 <;>
      simp_all [Check_Access_Rights_Permission,
        Check_Supervisor_Mode_Access_Permission, X86.CR4.SMAP,
        X86.CR0.WP, x86_runtime, get, getThe, liftM, bind, ExceptT.bind, ExceptT.run, ExceptT.mk,
        StateT.bind, ExceptT.bindCont, MonadStateOf.get, monadLift, MonadLift.monadLift, pure,
        ExceptT.pure, StateT.pure, ExceptT.lift, Functor.map, Bind.bind, StateT.map, StateT.get,
        Pure.pure, Except.mapError, HAnd.hAnd, AndOp.and,
        strictAnd, supportedIntegerCR4_extractLsb_smap cr4]
  rw [bus_wideTranslate_dispatch s l access _ cr4 lme shadow
    (bus_wideWalk s l access p mem ready smrr cr4 pks n maxPA ge le low4 low3 low2 low1 cet shadow)]
  spec_bind_with allow
  spec_bind_with (bus_isEPTEnabled_run s)
  spec_bind_with (specM_liftNoSourceException_run _ _ _ _ hmt)
  rfl

theorem bus_wideTranslateHigh [b : Bindings] (s : Cpu) (l : Address_Translation)
    (access : Memory_Access_Type) (p : Path) (mem : p.InRam (visible s.external) s.CR3 l.linear_address)
    (ready : p.Ready) (high : HighClear p) (smrr : Prelude.SMRRUnblocked b s)
    (cr4 : Prelude.SupportedIntegerCR4 s.CR4) (pks : s.CR4.PKS = 0)
    (maxPA : 32 ≤ b.processor.config.Max_Physical_Address ∧
      b.processor.config.Max_Physical_Address ≤ 52)
    (cet : ∃ bit, Prelude.ReportsCPUFeature b.processor s CPUID_CET_SS_Encoding bit)
    (shadow : l.is_shadow_stack_access = false) (lme : s.IA32_EFER.LME = 1)
    (cpl : l.translation_cpl = 0)
    (kernel : (p.translation l).is_user_mode_address = false)
    (writable : access = .Memory_Write ∨ access = .Memory_Read_Modify_Write →
      (p.translation l).is_write_allowed = true)
    (mt : Memory_Type) (hmt : (Get_Memory_Type (physical p.pte l.linear_address)
      (p.translation l).page_pat_pcd_pwt).run s = (.ok mt,s)) :
    (Translate l access).run s = (.ok { p.translation l with memory_type := mt },s) := by
  obtain ⟨n, hn, ge, le⟩ := wideWidth maxPA
  have sup : (l.translation_cpl == 3 && !l.is_implicit_supervisor_mode_access) = false := by
    rw [cpl]; rfl
  exact bus_wideTranslateSupervisor s l access p mem ready smrr cr4 pks n hn ge le
    (wideBits_of_high high.l4 ge le) (wideBits_of_high high.l3 ge le)
    (wideBits_of_high high.l2 ge le) (wideBits_of_high high.l1 ge le) cet shadow lme sup kernel
    writable mt hmt

end JobChannel.HTTPS.Agent.Low
