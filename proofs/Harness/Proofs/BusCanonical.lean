import Harness.Proofs.BusAccess

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.Low
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Harness.Proofs.KernelSupport.Paging Harness.Proofs.KernelSupport.LifterPaging Harness.Proofs.KernelSupport.KernelRamModel
open scoped X86.Runtime.Syntax

theorem bus_checkLASSViolation_run [X86.Machine.Bindings] (s : Cpu) (linear : Address_Translation)
    (h : Prelude.ReportsCPUFeature Bindings.processor s CPUID_LASS_Encoding false) :
    (Check_LASS_Violation linear).run s = (.ok (), s) := by
  have hc : (CPUID_LASS : X86.Runtime.SpecM X86.Exception Cpu Bool).run s = (.ok false, s) := by
    unfold CPUID_LASS
    exact readCPUIDFeature_run h
  unfold Check_LASS_Violation
  refine (specM_bind_run _ _ hc).trans ?_
  rfl

theorem bus_wideSetLAMCanonical_id [X86.Machine.Bindings] (s : Cpu) (x : BitVec 64)
    (hsup : s.CR4.extractLsb' 28 1 = 0) (h57 : s.CR3.extractLsb' 61 1 = 0)
    (h48 : s.CR3.extractLsb' 62 1 = 0) :
    (Set_LAM_Canonical x : X86.Runtime.SpecM X86.Exception Cpu (BitVec 64)) s = (.ok x, s) := by
  unfold Set_LAM_Canonical
  by_cases h63 : x.extractLsb' 63 1 = 1#1 <;>
  simp [X86.CR4.LAM_SUP, X86.CR3.LAM_U57, X86.CR3.LAM_U48, x86_runtime, bind, pure, get,
    getThe, ExceptT.bind, ExceptT.pure, ExceptT.mk, ExceptT.bindCont, StateT.bind,
    StateT.pure, MonadStateOf.get, StateT.get, Functor.map, StateT.map, Bind.bind, Pure.pure,
    ExceptT.lift, liftM, monadLift, MonadLiftT.monadLift, MonadLift.monadLift, hsup, h57, h48, h63]

theorem bus_wideCanonicalData [Bindings] (s : Cpu) (address : BitVec 64) (count : Nat)
    (hpg : s.CR0.extractLsb' 31 1 = 1) (hpae : s.CR4.extractLsb' 5 1 = 1)
    (hla57 : s.CR4.extractLsb' 12 1 = 0) (hlme : s.IA32_EFER.LME = 1)
    (lam : ∃ bit, Prelude.ReportsCPUFeature Bindings.processor s CPUID_LAM_Encoding bit)
    (hset : ∀ x, (Set_LAM_Canonical x : X86.Runtime.SpecM X86.Exception Cpu (BitVec 64)) s =
      (.ok x, s))
    (hpos : 0 < count)
    (hfirst : Is_Canonical_Wrt_Position address 48 = .ok true)
    (hlast : Is_Canonical_Wrt_Position (address + BitVec.ofNat 64 count - 1#64) 48 = .ok true)
    (ignoreLAM : Bool) :
    (Is_Canonical_Wrt_Paging_Mode address ((count : Int) * 8) ignoreLAM).run s = (.ok true, s) := by
  obtain ⟨bit,hr⟩ := lam
  have hl : CPUID_LAM s = (.ok bit,s) := by unfold CPUID_LAM; exact readCPUIDFeature_run hr
  have hnonneg : 0 ≤ ((count : Int) * 8) := by omega
  have hnonzero : ((count : Int) * 8) ≠ 0 := by omega
  cases bit <;> cases ignoreLAM <;>
  simp [Is_Canonical_Wrt_Paging_Mode, hl, hset, cr0PG_eq, cr4PAE_eq, X86.CR4.LA57, bind, pure, get,
    getThe, ExceptT.bind, ExceptT.pure, ExceptT.run, ExceptT.mk, ExceptT.bindCont, StateT.bind,
    StateT.pure, MonadStateOf.get, StateT.get, Functor.map, StateT.map, Bind.bind, Pure.pure,
    ExceptT.lift, liftM, monadLift, MonadLiftT.monadLift, MonadLift.monadLift, x86_runtime,
    hpg, hpae, hla57, hlme, stdSubtractInt_eq_ok (n := 64) _ _ (by decide),
    hfirst, Except.mapError, strictAnd, HAnd.hAnd, AndOp.and, Bool.and, hnonneg, hnonzero] <;>
  rw [hlast] <;> rfl

theorem bus_wideCanonicalLow [Bindings] (s : Cpu) (address : BitVec 64) (count : Nat)
    (hcr0 : Prelude.SupportedIntegerCR0 s.CR0) (hcr4 : Prelude.SupportedIntegerCR4 s.CR4)
    (hlme : s.IA32_EFER.LME = 1)
    (lam : ∃ bit, Prelude.ReportsCPUFeature Bindings.processor s CPUID_LAM_Encoding bit)
    (hset : ∀ x, (Set_LAM_Canonical x : X86.Runtime.SpecM X86.Exception Cpu (BitVec 64)) s =
      (.ok x, s))
    (haddr : address.toNat < 2^32) (hbound : address.toNat + count ≤ 2^32)
    (ignoreLAM : Bool := false) :
    (Is_Canonical_Wrt_Paging_Mode address ((count : Int) * 8) ignoreLAM).run s = (.ok true, s) := by
  have hfirst := isCanonicalWrtPosition48_run_of_low32 address haddr
  have hpg := supportedIntegerCR0_extractLsb_pg hcr0
  have hpae := supportedIntegerCR4_extractLsb_pae hcr4
  have hla57 := supportedIntegerCR4_extractLsb_la57 hcr4
  rcases Nat.eq_zero_or_pos count with rfl | hpos
  · obtain ⟨bit,hr⟩ := lam
    have hl : CPUID_LAM s = (.ok bit,s) := by unfold CPUID_LAM; exact readCPUIDFeature_run hr
    cases bit
    · exact isCanonicalWrtPagingMode_run_zero s address hpg hpae hla57 hlme hl hfirst ignoreLAM
    · cases ignoreLAM <;>
      simp [Is_Canonical_Wrt_Paging_Mode, hl, hset, cr0PG_eq, cr4PAE_eq, X86.CR4.LA57, bind, pure,
        get, getThe, ExceptT.bind, ExceptT.pure, ExceptT.run, ExceptT.mk, ExceptT.bindCont,
        StateT.bind, StateT.pure, MonadStateOf.get, StateT.get, Functor.map, StateT.map, Bind.bind,
        Pure.pure, ExceptT.lift, liftM, monadLift, MonadLiftT.monadLift, MonadLift.monadLift,
        x86_runtime, hpg, hpae, hla57, hlme, hfirst, Except.mapError, strictAnd, HAnd.hAnd,
        AndOp.and, Bool.and]
  have hlast : Is_Canonical_Wrt_Position
      (address + BitVec.ofNat 64 count - 1#64) 48 = .ok true := by
    apply isCanonicalWrtPosition48_run_of_low32
    have ha : (address + BitVec.ofNat 64 count).toNat = address.toNat + count := by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (a := count) (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [BitVec.toNat_sub_of_le (by simp only [BitVec.le_def, BitVec.toNat_ofNat]; omega)]
    simp only [BitVec.toNat_ofNat]
    omega
  exact bus_wideCanonicalData s address count hpg hpae hla57 hlme lam hset hpos hfirst hlast ignoreLAM

theorem bus_wideCheckLASS [Bindings] (s : Cpu) (lin : Address_Translation)
    (lass : ∃ bit, Prelude.ReportsCPUFeature Bindings.processor s CPUID_LASS_Encoding bit)
    (hcr4 : s.CR4.extractLsb' 27 1 = 0) :
    (Check_LASS_Violation lin).run s = (.ok (), s) := by
  obtain ⟨bit,hr⟩ := lass
  cases bit
  · exact bus_checkLASSViolation_run s lin hr
  · have hc : CPUID_LASS s = (.ok true,s) := by unfold CPUID_LASS; exact readCPUIDFeature_run hr
    simp [Check_LASS_Violation, hc, X86.CR4.LASS, bind, pure,
      get, getThe, ExceptT.bind, ExceptT.pure, ExceptT.run, ExceptT.mk, ExceptT.bindCont,
      StateT.bind, StateT.pure, MonadStateOf.get, StateT.get, Functor.map, StateT.map, Bind.bind,
      Pure.pure, ExceptT.lift, liftM, monadLift, MonadLiftT.monadLift, MonadLift.monadLift,
      x86_runtime, hcr4, HOr.hOr, OrOp.or, strictOr]

end JobChannel.HTTPS.Agent.Low
