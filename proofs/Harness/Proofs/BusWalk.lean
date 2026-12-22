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

theorem bus_wideReserved_run (s : Cpu) (n : Nat) (le : n ≤ 52) (e : BitVec 64)
    (low : e.extractLsb' n (52 - n) = 0)
    (hc : ((51 : Int) - (n : Int) + 1).toNat = ((52 : Int) + -(n : Int)).toNat) :
    (do
      let w ← (do
        Runtime.assert (decide ((n : Int) ≤ 52))
        let x ← Runtime.requireSliceInclusive e 51 (n : Int)
        pure (BitVec.cast hc x : Runtime.Bits (52 + -(n : Int))))
      liftM (Std.Bits.Is_Zero w) : Runtime.SpecM X86.Exception Cpu Bool).run s = (.ok true, s) := by
  have a1 : decide ((n : Int) ≤ 52) = true := by simp; omega
  have v : Runtime.BitSlice.validInclusive e 51 (n : Int) = true := by
    simp [Runtime.BitSlice.validInclusive, Runtime.BitSlice.size]; omega
  have z : (BitVec.cast hc (BitVec.extractLsb' n ((51 : Int) - (n : Int) + 1).toNat e) :
      Runtime.Bits (52 + -(n : Int))) = 0 := by
    apply BitVec.eq_of_toNat_eq
    have h1 : ((51 : Int) - (n : Int) + 1).toNat = 52 - n := by omega
    rw [BitVec.toNat_cast]
    have := congrArg BitVec.toNat low
    simp only [BitVec.extractLsb'_toNat] at this ⊢
    rw [h1]; simpa using this
  have pos : (0 : Int) ≤ 52 + -(n : Int) := by omega
  simp [Runtime.requireSliceInclusive, a1, v, Runtime.assert, z, Std.Bits.Is_Zero, Std.Bits.Zero,
    liftM, monadLift, MonadLift.monadLift, bind, ExceptT.bind, ExceptT.run, ExceptT.mk, StateT.bind,
    ExceptT.bindCont, pure, ExceptT.pure, StateT.pure, Except.pure, pos,
    Runtime.zeroBits, Except.bind, Except.mapError]

private theorem bus_wideEntry_read [b : Bindings] {s : Cpu} (smrr : Prelude.SMRRUnblocked b s)
    {pa value : BitVec 64} (h : EntryAt (visible s.external) pa value)
    (va : BitVec 64) (pat : BitVec 3) (level : Paging_Level_Type) :
    (Physical_Mem_Read_PTW va pa 64 pat level).run s = (.ok value, s) := by
  obtain ⟨bytes, hm, rfl⟩ := h
  exact bus_physicalMemReadPTW64_run s smrr va pa pat level bytes (fun i hi => (bus_read _ _).trans (hm i hi))

private theorem bus_wideKeys_disabled {s : Cpu} (cr4 : Prelude.SupportedIntegerCR4 s.CR4)
    (pks : s.CR4.PKS = 0) (l : Address_Translation) (access : Memory_Access_Type)
    (key : BitVec 4) (user : Bool) :
    (Check_Protection_Key_Access_Violation l access key user).run s = (.ok (), s) := by
  cases user
  · unfold Check_Protection_Key_Access_Violation
    split
    · rfl
    · have hpks : X86.CR4.PKS.run s = (.ok 0, s) := by
        change (Except.ok s.CR4.PKS, s) = _
        rw [pks]
      spec_bind_with hpks
      repeat spec_bind_rfl!
      rfl
  · exact bus_checkProtectionKeyAccessViolation_run s cr4 l access key

private theorem bus_widePreset_leaf_run [Bindings] (s : Cpu) (va pa : BitVec 64) (pat : BitVec 3)
    (v : BitVec 64) (a : Level_5_Or_4_Paging_PTE_Type.A v = 1)
    (d : Level_5_Or_4_Paging_PTE_Type.D v = 1) (update : Bool) :
    (Page_AD_Bit_Update va pa pat v[0 +: 8] .PTE update).run s = (.ok (), s) := by
  have ha : AD_Assist_Byte.A v[0 +: 8] = 1 := by
    change v.extractLsb' 5 1 = 1 at a
    change (v.extractLsb' 0 8).extractLsb' 5 1 = 1
    rw [BitVec.extractLsb'_extractLsb'_of_le (by decide)]
    assumption
  have hd : AD_Assist_Byte.D v[0 +: 8] = 1 := by
    change v.extractLsb' 6 1 = 1 at d
    change (v.extractLsb' 0 8).extractLsb' 6 1 = 1
    rw [BitVec.extractLsb'_extractLsb'_of_le (by decide)]
    assumption
  unfold Page_AD_Bit_Update
  simp only [ha, hd, BEq.rfl, HAnd.hAnd, AndOp.and, HOr.hOr, OrOp.or, strictAnd, strictOr, Bool.true_or, Bool.and_self, ite_true]
  rfl

private theorem bus_wideWrite_permission (s : Cpu) (tr : Translation) (l : Address_Translation)
    (access : Memory_Access_Type) (c : Prop) [Decidable c] (cr4 : Prelude.SupportedIntegerCR4 s.CR4)
    (shadow : l.is_shadow_stack_access = false)
    (write : access = .Memory_Write ∨ access = .Memory_Read_Modify_Write) :
    ∃ b, (if c then Check_User_Mode_Access_Permission tr l access
          else Check_Supervisor_Mode_Access_Permission tr l access).run s = (.ok b,s) := by
  rcases write with rfl | rfl <;> split <;>
    cases hu : tr.is_user_mode_address <;> cases hw : tr.is_write_allowed <;>
    by_cases wp : s.CR0.extractLsb' 16 1 = 0#1 <;>
    simp [Check_User_Mode_Access_Permission, Check_Supervisor_Mode_Access_Permission, X86.CR4.SMAP,
      X86.CR0.WP, get, getThe, liftM, bind, ExceptT.bind, ExceptT.run, ExceptT.mk, StateT.bind,
      ExceptT.bindCont, MonadStateOf.get, monadLift, MonadLift.monadLift, pure, ExceptT.pure,
      StateT.pure, ExceptT.lift, Functor.map, Bind.bind, StateT.map, StateT.get, Pure.pure,
      x86_runtime, supportedIntegerCR4_extractLsb_smap cr4, shadow, hu, hw, wp] <;>
    first | exact Or.inl rfl | exact Or.inr rfl | (split <;> first | exact Or.inl rfl | exact Or.inr rfl)

theorem bus_wideWalk [b : Bindings] (s : Cpu) (l : Address_Translation) (access : Memory_Access_Type)
    (p : Path) (mem : p.InRam (visible s.external) s.CR3 l.linear_address) (v : p.Ready)
    (smrr : Prelude.SMRRUnblocked b s) (cr4 : Prelude.SupportedIntegerCR4 s.CR4)
    (pks : s.CR4.PKS = 0) (n : Nat) (maxPA : b.processor.config.Max_Physical_Address = (n : Int))
    (ge : 32 ≤ n) (le : n ≤ 52)
    (low4 : p.pml4e.extractLsb' n (52 - n) = 0) (low3 : p.pdpte.extractLsb' n (52 - n) = 0)
    (low2 : p.pde.extractLsb' n (52 - n) = 0) (low1 : p.pte.extractLsb' n (52 - n) = 0)
    (cet : ∃ b, Prelude.ReportsCPUFeature Bindings.processor s CPUID_CET_SS_Encoding b)
    (shadow : l.is_shadow_stack_access = false) :
    (Translate_With_4Level_Paging l access).run s = (.ok (p.translation l),s) := by
  obtain ⟨cet, hCET⟩ := cet
  have readCet : (CPUID_CET_SS : Runtime.SpecM X86.Exception Cpu Bool).run s = (.ok cet,s) := by
    unfold CPUID_CET_SS
    exact readCPUIDFeature_run hCET
  have guard : (Runtime.guardedBool true (fun () => HLAT.Is_Address_Enabled l.linear_address)).run s =
      (.ok ⟨false, fun _ => rfl⟩, s) := by
    unfold Runtime.guardedBool
    simp only [dite_true]
    rw [specM_bind_run _ _ (bus_hlatIsAddressEnabled_run s l.linear_address)]
    rfl
  have mx : (liftM (Config.Read.Max_Physical_Address (exception := X86.Exception)) :
      Runtime.SpecM X86.Exception Cpu Int).run s = (.ok (n : Int),s) := by
    show (Config.Read.Max_Physical_Address,s) = _
    unfold Config.Read.Max_Physical_Address
    rw [show (Config.Value.Max_Physical_Address.value : Int) = (n : Int) from maxPA]
    have r : Runtime.inRange (n : Int) 32 52 = true := by
      simp only [Runtime.inRange, Bool.and_eq_true, decide_eq_true_eq]; omega
    simp only [Config.Check.Max_Physical_Address, Runtime.assert, r]
    rfl
  rw [Translate_With_4Level_Paging]
  spec_bind_with guard
  spec_bind_with (show (get : Runtime.SpecM X86.Exception Cpu Cpu).run s = (.ok s,s) from rfl)
  spec_bind_with (show (pure (Runtime.sliceInclusive s.CR3 51 12) :
    Runtime.SpecM X86.Exception Cpu (BitVec 40)).run s = (.ok _,s) from rfl)
  spec_bind_with (show (Std.Bits.Zero 12 : Runtime.SpecM X86.Exception Cpu _).run s = (.ok 0,s) from rfl)
  spec_bind_with (show (Std.Bits.Zero 3 : Runtime.SpecM X86.Exception Cpu _).run s = (.ok 0,s) from rfl)
  spec_bind_with (show (X86.CR3.PCD : Runtime.SpecM X86.Exception Cpu _).run s =
    (.ok (s.CR3.extractLsb' 4 1),s) from rfl)
  spec_bind_with (show (X86.CR3.PWT : Runtime.SpecM X86.Exception Cpu _).run s =
    (.ok (s.CR3.extractLsb' 3 1),s) from rfl)
  refine (specM_bind_run _ _ (t := s) rfl).trans ?_
  spec_bind_with (bus_wideEntry_read smrr mem.l4 _ _ _)
  simp only [v.present4, v.small4, v.accessed4, v.executable4, BitVec.reduceBEq,
    Bool.false_eq_true, ↓reduceIte, HOr.hOr, OrOp.or, HAnd.hAnd, AndOp.and,
    strictAnd, strictOr, Bool.and_false, Bool.false_and, Bool.false_or,
    Bool.or_false]
  spec_bind_rfl!
  spec_bind_rfl!
  spec_bind_with mx
  refine (specM_bind_run _ _ (value := true) (t := s) ?_).trans ?_
  · rw [specM_bind_run _ _ mx]
    exact bus_wideReserved_run s n le _ low4 _
  simp only [Bool.not_true, Bool.and_false, Bool.or_false]
  refine (specM_bind_run _ _ (t := s) rfl).trans ?_
  spec_bind_with (show (Std.Bits.Zero 12 : Runtime.SpecM X86.Exception Cpu _).run s = (.ok 0,s) from rfl)
  refine (specM_bind_run _ _ (t := s) rfl).trans ?_
  spec_bind_with (bus_wideEntry_read smrr mem.l3 _ _ _)
  simp only [v.present3, v.small3, v.accessed3, v.executable3, BitVec.reduceBEq,
    Bool.false_eq_true, ↓reduceIte, Bool.and_false, Bool.false_or]
  spec_bind_rfl!
  spec_bind_with mx
  refine (specM_bind_run _ _ (value := true) (t := s) ?_).trans ?_
  · rw [specM_bind_run _ _ mx]
    exact bus_wideReserved_run s n le _ low3 _
  simp only [Bool.not_true, Bool.and_false]
  refine (specM_bind_run _ _ (t := s) rfl).trans ?_
  spec_bind_with (show (Std.Bits.Zero 12 : Runtime.SpecM X86.Exception Cpu _).run s = (.ok 0,s) from rfl)
  refine (specM_bind_run _ _ (t := s) rfl).trans ?_
  spec_bind_with (bus_wideEntry_read smrr mem.l2 _ _ _)
  simp only [v.present2, v.small2, v.accessed2, v.executable2, BitVec.reduceBEq,
    Bool.false_eq_true, ↓reduceIte, Bool.and_false, Bool.false_or]
  spec_bind_rfl!
  spec_bind_with mx
  refine (specM_bind_run _ _ (value := true) (t := s) ?_).trans ?_
  · rw [specM_bind_run _ _ mx]
    exact bus_wideReserved_run s n le _ low2 _
  simp only [Bool.not_true, Bool.and_false]
  refine (specM_bind_run _ _ (t := s) rfl).trans ?_
  spec_bind_with (show (Std.Bits.Zero 12 : Runtime.SpecM X86.Exception Cpu _).run s = (.ok 0,s) from rfl)
  refine (specM_bind_run _ _ (t := s) rfl).trans ?_
  spec_bind_with (bus_wideEntry_read smrr mem.l1 _ _ _)
  simp only [v.present1, v.accessed1, v.executable1, BitVec.reduceBEq,
    Bool.false_eq_true, ↓reduceIte, Bool.and_false, Bool.false_and, Bool.false_or]
  spec_bind_rfl!
  spec_bind_with mx
  refine (specM_bind_run _ _ (value := true) (t := s) ?_).trans ?_
  · rw [specM_bind_run _ _ mx]
    exact bus_wideReserved_run s n le _ low1 _
  simp only [Bool.not_true, Bool.and_false]
  refine (specM_bind_run _ _ (t := s) rfl).trans ?_
  spec_bind_with (show (Std.Bits.Zero 12 : Runtime.SpecM X86.Exception Cpu _).run s = (.ok 0,s) from rfl)
  refine (specM_bind_run _ _ (t := s) rfl).trans ?_
  spec_bind_with (bus_wideKeys_disabled cr4 pks l access _ _)
  cases access <;>
    repeat first
      | spec_bind_with readCet
      | spec_bind_with (bus_widePreset_leaf_run s _ _ _ _ v.accessed1 v.dirty _)
      | spec_bind_rfl!
  all_goals first | rfl | (
    first
      | obtain ⟨_, hp⟩ := bus_wideWrite_permission s (p.translation l) l .Memory_Write
          ((l.translation_cpl == 3 && !l.is_implicit_supervisor_mode_access) = true) cr4 shadow (Or.inl rfl)
        spec_bind_with hp
      | obtain ⟨_, hp⟩ := bus_wideWrite_permission s (p.translation l) l .Memory_Read_Modify_Write
          ((l.translation_cpl == 3 && !l.is_implicit_supervisor_mode_access) = true) cr4 shadow (Or.inr rfl)
        spec_bind_with hp
    spec_bind_with (bus_widePreset_leaf_run s _ _ _ _ v.accessed1 v.dirty _)
    rfl)

end JobChannel.HTTPS.Agent.Low
