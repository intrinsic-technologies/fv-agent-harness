import Harness.Proofs.KernelSupport.KernelRamModel

set_option autoImplicit false
namespace JobChannel.Startup.RingThree
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Harness.Proofs.KernelSupport.Paging Harness.Proofs.KernelSupport.KernelRamModel
open scoped X86.Runtime.Syntax

def Addressable (p : Path) (n : Nat) : Prop :=
  p.pml4e.toNat < 2^n ∧ p.pdpte.toNat < 2^n ∧ p.pde.toNat < 2^n ∧ p.pte.toNat < 2^n

private theorem clear_high {e : BitVec 64} {n : Nat} (h : e.toNat < 2^n) :
    e.extractLsb' n (52-n) = 0 := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.extractLsb', Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt h]

private theorem walk_to_translate [Bindings] (s : RamState) (l : Address_Translation)
    (access : Memory_Access_Type) (tr : Translation) (cr4 : Prelude.SupportedIntegerCR4 s.CR4)
    (lme : s.IA32_EFER.LME = 1) (shadow : l.is_shadow_stack_access = false)
    (walked : (Translate_With_4Level_Paging l access).run s = (.ok tr,s)) :
    (Translate l access).run s = (do
      Check_Access_Rights_Permission tr l access
      let mut t := tr
      if ← Is_EPT_Enabled then t ← EPT.Translate t access false .Paging_Level_Unknown
      let mt ← Runtime.liftNoSourceException (Get_Memory_Type t.physical_address t.page_pat_pcd_pwt)
      return { t with memory_type := mt }).run s := by
  have pae : (X86.CR4.PAE : Runtime.SpecM X86.Exception RamState _).run s = (.ok 1,s) := by
    rw [cr4PAE_run, supportedIntegerCR4_extractLsb_pae cr4]
  have la57 : (X86.CR4.LA57 : Runtime.SpecM X86.Exception RamState _).run s = (.ok 0,s) := by
    change (Except.ok (s.CR4.extractLsb' 12 1),s) = _
    rw [supportedIntegerCR4_extractLsb_la57 cr4]
  unfold Translate
  spec_bind_with pae
  spec_bind_with (show (get : Runtime.SpecM X86.Exception RamState RamState).run s = (.ok s,s) from rfl)
  rw [lme]
  spec_bind_with la57
  spec_bind_with walked
  rw [shadow]
  rfl

private theorem user_access [Bindings] (s : RamState) (l : Address_Translation) (tr : Translation)
    (cpl : l.translation_cpl = 3) (explicit : l.is_implicit_supervisor_mode_access = false)
    (shadow : l.is_shadow_stack_access = false)
    (user : tr.is_user_mode_address = true) (exec : tr.is_execute_disabled = false)
    (mode : Memory_Access_Type) (write : mode = .Memory_Write ∨ mode = .Memory_Read_Modify_Write →
      tr.is_write_allowed = true) :
    (Check_Access_Rights_Permission tr l mode).run s = (.ok (),s) := by
  unfold Check_Access_Rights_Permission Is_User_Mode_Access
  rw [cpl, explicit]
  cases mode <;> simp at write
  all_goals simp [Check_User_Mode_Access_Permission, *, x86_runtime, get,
    getThe, liftM, bind, ExceptT.bind, ExceptT.run, ExceptT.mk, StateT.bind,
    ExceptT.bindCont, MonadStateOf.get, monadLift, MonadLift.monadLift, pure,
    ExceptT.pure, StateT.pure, ExceptT.lift, Functor.map, Bind.bind, StateT.map, StateT.get,
    Pure.pure, Except.pure, Except.mapError, HOr.hOr, OrOp.or, strictOr, HAnd.hAnd,
    AndOp.and, strictAnd]

abbrev physicalBits [b : Bindings] := b.processor.config.Max_Physical_Address.toNat

theorem translate_user [b : Bindings] (s : RamState) (l : Address_Translation)
    (p : Path) (mem : p.InRam s.external s.CR3 l.linear_address)
    (ready : p.Ready) (fits : Addressable p physicalBits)
    (smrr : Prelude.SMRRUnblocked b s) (cr4 : Prelude.SupportedIntegerCR4 s.CR4)
    (pks : s.CR4.PKS = 0) (width : 32 ≤ b.processor.config.Max_Physical_Address ∧
      b.processor.config.Max_Physical_Address ≤ 52)
    (cet : ∃ bit, Prelude.ReportsCPUFeature b.processor s CPUID_CET_SS_Encoding bit)
    (shadow : l.is_shadow_stack_access = false) (lme : s.IA32_EFER.LME = 1)
    (cpl : l.translation_cpl = 3) (explicit : l.is_implicit_supervisor_mode_access = false)
    (user : (p.translation l).is_user_mode_address = true)
    (mode : Memory_Access_Type) (write : mode = .Memory_Write ∨ mode = .Memory_Read_Modify_Write →
      (p.translation l).is_write_allowed = true)
    (mt : Memory_Type) (hmt : (Get_Memory_Type (physical p.pte l.linear_address)
      (p.translation l).page_pat_pcd_pwt).run s = (.ok mt,s)) :
    (Translate l mode).run s = (.ok {p.translation l with memory_type := mt},s) := by
  have num : b.processor.config.Max_Physical_Address = (physicalBits : Int) := by
    unfold physicalBits
    omega
  have walked := wideWalk s l mode p mem ready smrr cr4 pks physicalBits num
    (by unfold physicalBits; omega) (by unfold physicalBits; omega)
    (clear_high fits.1) (clear_high fits.2.1) (clear_high fits.2.2.1)
    (clear_high fits.2.2.2) cet shadow
  rw [walk_to_translate s l _ _ cr4 lme shadow walked]
  spec_bind_with (user_access s l _ cpl explicit shadow user rfl mode write)
  spec_bind_with (isEPTEnabled_run s)
  spec_bind_with (specM_liftNoSourceException_run _ _ _ _ hmt)
  rfl

end JobChannel.Startup.RingThree
