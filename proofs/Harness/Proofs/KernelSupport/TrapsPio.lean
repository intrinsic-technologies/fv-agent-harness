import Kernel.Spec.Platform
import X86Proofs.Step.Wrapper
import X86Proofs.Step.PrefixScan
import X86Proofs.Step.Escape
import X86Proofs.Step.DecodeAt
import X86Proofs.Step.Decode.Legacy0
import X86Proofs.Step.Decode.Legacy1Opcode05
import X86Proofs.Step.Memory
import X86Proofs.Step.Address
import X86Proofs.Instructions.Cld.Generated.Flags.Step
import X86Proofs.Lift.BareMachine

namespace Harness.Proofs.KernelSupport.TrapsPio

set_option backward.isDefEq.lazyWhnfCore false

open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs X86Proofs.Lift Kernel.Spec.Platform

theorem writeSlice_ofValue (v : BitVec 64) (lo width : Nat) (x : BitVec width) :
    X86.Runtime.InitializedBits.writeSlice (size := 64)
      (X86.Runtime.InitializedBits.ofValue (size := 64) v) (lo : Int) (width : Int) x =
      X86.Runtime.InitializedBits.ofValue (size := 64)
        (X86.Runtime.setSlice (size := 64) v lo width x) := by
  have hzero : X86.Runtime.setSlice (size := 64) 0#64 lo width (0 : BitVec width) = 0#64 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [getLsbD_setSlice _ _ _ _ _ hi]
    split <;> simp
  unfold X86.Runtime.InitializedBits.writeSlice X86.Runtime.InitializedBits.ofValue
  change X86.Runtime.InitializedBits.mk (size := 64)
      (X86.Runtime.setSlice (size := 64) v lo width x)
      (X86.Runtime.setSlice (size := 64) 0#64 lo width (0 : BitVec width)) =
    X86.Runtime.InitializedBits.mk (size := 64)
      (X86.Runtime.setSlice (size := 64) v lo width x) 0#64
  rw [hzero]

theorem isSystemSegment_nullDataSegment (cs : Segment) :
    Is_System_Segment (nullDataSegment cs) = Except.ok false := by
  unfold nullDataSegment Is_System_Segment
  simp [Segment_Descriptor.S.partial, X86.Runtime.readInitialized, x86_runtime,
    bind, pure, Except.bind, Except.pure, HAnd.hAnd, AndOp.and, strictAnd]

theorem isNullSegmentSelector_nullDataSegment (cs : Segment) :
    Is_Null_Segment_Selector (nullDataSegment cs).selector = Except.ok true := by
  unfold nullDataSegment Is_Null_Segment_Selector
  simp [Segment_Selector.Index, Segment_Selector.TI, x86_runtime, bind, pure,
    Except.bind, Except.pure, HAnd.hAnd, AndOp.and, strictAnd]

theorem getSegmentBase_nullDataSegment (cs : Segment) :
    Get_Segment_Base (nullDataSegment cs) = Except.ok 0#64 := by
  unfold nullDataSegment Get_Segment_Base
  simp [Descriptor_High.Base_High.partial, Segment_Descriptor.Base.partial, x86_runtime,
    bind, pure, Except.bind, Except.pure]

theorem computeLinearAddress_nullDataSegment_of_flat {σ : Type} (s : X86.State σ)
    (seg cs : Segment) (offset : BitVec 64) (hcs : FlatCode64 cs) (hlma : s.IA32_EFER.LMA = 1)
    (hdata : seg.is_64bit_mode_data_segment.isSome) :
    (Compute_Linear_Address (nullDataSegment seg) offset cs).run s = (.ok offset, s) := by
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hdata
  have hsys := isSystemSegment_nullDataSegment seg
  have hbase := getSegmentBase_nullDataSegment seg
  unfold Compute_Linear_Address
  rw [specM_bind_run _ _ (hcs.is64Bit s hlma)]
  cases b
  · rw [hsys]
    simp [nullDataSegment, hb, X86.Runtime.readInitialized, x86_runtime, bind, pure,
      Except.mapError, monadLift, MonadLift.monadLift, MonadLiftT.monadLift,
      liftM, ExceptT.mk, ExceptT.run, ExceptT.pure, ExceptT.bind, ExceptT.bindCont,
      StateT.bind, StateT.pure, HOr.hOr, OrOp.or, strictOr]
  · rw [hsys, hbase]
    simp [nullDataSegment, hb, X86.Runtime.readInitialized, x86_runtime, bind, pure,
      Except.mapError, monadLift, MonadLift.monadLift, MonadLiftT.monadLift,
      liftM, ExceptT.mk, ExceptT.run, ExceptT.pure, ExceptT.bind, ExceptT.bindCont,
      StateT.bind, StateT.pure, HOr.hOr, OrOp.or, strictOr, BitVec.zero_add]

theorem computeLinearAddress_nullDataSegment_flat {σ : Type} (s : X86.State σ)
    (cs : Segment) (offset : BitVec 64) (hcs : FlatCode64 cs) (hlma : s.IA32_EFER.LMA = 1)
    (hdata : cs.is_64bit_mode_data_segment.isSome) :
    (Compute_Linear_Address (nullDataSegment cs) offset cs).run s = (.ok offset, s) :=
  computeLinearAddress_nullDataSegment_of_flat s cs cs offset hcs hlma hdata

structure FlatFetchReady [instBindings : Bindings] (s : RamState) : Prop where
  cs : FlatCode64 s.CS
  csIsCode : s.CS.is_code.isSome
  csDataFlag : s.CS.is_64bit_mode_data_segment.isSome
  cr0 : Prelude.SupportedIntegerCR0 s.CR0
  cr3 : s.CR3 = 0x1000
  cr4 : Prelude.SupportedIntegerCR4 s.CR4
  efer : Prelude.SupportedIntegerEFER s.IA32_EFER
  maxPhysical : Bindings.processor.config.Max_Physical_Address = 52
  early : Bindings.processor.config.Feature_Early_Page_Access_Bit_Update = false
  lam : Prelude.ReportsCPUFeature Bindings.processor s CPUID_LAM_Encoding false
  lass : Prelude.ReportsCPUFeature Bindings.processor s CPUID_LASS_Encoding false
  cetSS : ∃ b, Prelude.ReportsCPUFeature Bindings.processor s CPUID_CET_SS_Encoding b
  smrr : Prelude.SMRRUnblocked instBindings s
  memoryType : Prelude.WriteBackMemoryType instBindings s 0
  tables : IdentityPageTableMemory s.external

theorem FlatFetchReady.afterFetches [Bindings] {s : RamState} (h : FlatFetchReady s) (k : Nat) :
    FlatFetchReady (X86Proofs.afterFetches s k) :=
  have hst := SameControls.afterFetches s k
  ⟨h.cs, h.csIsCode, h.csDataFlag, h.cr0, h.cr3, h.cr4, h.efer, h.maxPhysical, h.early,
    reportsCPUFeature_of_sameControls hst h.lam, reportsCPUFeature_of_sameControls hst h.lass,
    h.cetSS.imp fun _ => reportsCPUFeature_of_sameControls hst,
    smrrUnblocked_of_sameControls hst h.smrr,
    writeBackMemoryType_of_sameControls hst h.memoryType, h.tables⟩

theorem FlatFetchReady.beforeFetch [Bindings] {s : RamState} (h : FlatFetchReady s) :
    FlatFetchReady (X86Proofs.beforeFetch s) :=
  have hst := SameControls.beforeFetch s
  ⟨h.cs, h.csIsCode, h.csDataFlag, h.cr0, h.cr3, h.cr4, h.efer, h.maxPhysical, h.early,
    reportsCPUFeature_of_sameControls hst h.lam, reportsCPUFeature_of_sameControls hst h.lass,
    h.cetSS.imp fun _ => reportsCPUFeature_of_sameControls hst,
    smrrUnblocked_of_sameControls hst h.smrr,
    writeBackMemoryType_of_sameControls hst h.memoryType, h.tables⟩

theorem setSegmentBase_getSegmentBase (val : BitVec 64) (seg : Segment) (d dh : BitVec 64)
    (hdesc : seg.descriptor = X86.Runtime.InitializedBits.ofValue (size := 64) d)
    (hdesch : seg.descriptor_high = X86.Runtime.InitializedBits.ofValue (size := 64) dh) :
    ∃ seg', Set_Segment_Base val seg = Except.ok seg' ∧ Get_Segment_Base seg' = Except.ok val := by
  let d1 : BitVec 64 := X86.Runtime.setSlice (size := 64) d 16 16 (BitVec.extractLsb' 0 16 (BitVec.extractLsb' 0 32 val))
  let d2 : BitVec 64 := X86.Runtime.setSlice (size := 64) d1 32 8 (BitVec.extractLsb' 16 8 (BitVec.extractLsb' 0 32 val))
  let d3 : BitVec 64 := X86.Runtime.setSlice (size := 64) d2 56 8 (BitVec.extractLsb' 24 8 (BitVec.extractLsb' 0 32 val))
  let dh1 : BitVec 64 := X86.Runtime.setSlice (size := 64) dh 0 32 (BitVec.extractLsb' 0 32 (BitVec.extractLsb' 32 32 val))
  let seg' : Segment :=
    { seg with
      descriptor := X86.Runtime.InitializedBits.ofValue (size := 64) d3
      descriptor_high := X86.Runtime.InitializedBits.ofValue (size := 64) dh1 }
  have hset : Set_Segment_Base val seg = Except.ok seg' := by
    unfold Set_Segment_Base Segment_Descriptor.setBase.partial Descriptor_High.setBase_High.partial
    simp only [hdesc, hdesch, x86_runtime, bind, pure, Except.bind, Except.pure]
    change Except.ok { seg with
      descriptor :=
        (((X86.Runtime.InitializedBits.ofValue (size := 64) d).writeSlice (16 : Nat) (16 : Nat)
            (BitVec.extractLsb' 0 16 (BitVec.extractLsb' 0 32 val))).writeSlice (32 : Nat) (8 : Nat)
            (BitVec.extractLsb' 16 8 (BitVec.extractLsb' 0 32 val))).writeSlice (56 : Nat) (8 : Nat)
            (BitVec.extractLsb' 24 8 (BitVec.extractLsb' 0 32 val))
      descriptor_high :=
        (X86.Runtime.InitializedBits.ofValue (size := 64) dh).writeSlice (0 : Nat) (32 : Nat)
          (BitVec.extractLsb' 0 32 (BitVec.extractLsb' 32 32 val)) } = Except.ok seg'
    rw [writeSlice_ofValue, writeSlice_ofValue, writeSlice_ofValue, writeSlice_ofValue]
  refine ⟨seg', hset, ?_⟩
  have hbh : BitVec.extractLsb' 0 32 dh1 = BitVec.extractLsb' 32 32 val := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [dh1, BitVec.getLsbD_extractLsb', hi, decide_true, Nat.zero_add, Bool.true_and]
    rw [getLsbD_setSlice _ _ _ _ _ (by omega)]
    simp only [Nat.zero_le, show i < 0 + 32 by omega, and_self, ↓reduceIte, Nat.sub_zero,
      BitVec.getLsbD_extractLsb', decide_true, Nat.zero_add, Bool.true_and]
  have hbl : BitVec.extractLsb' 56 8 d3 ++ BitVec.extractLsb' 32 8 d3 ++
      BitVec.extractLsb' 16 16 d3 = BitVec.extractLsb' 0 32 val := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_append]
    by_cases h16 : i < 16
    · simp only [h16, ↓reduceIte, BitVec.getLsbD_extractLsb', decide_true,
        Bool.true_and, d3, d2, d1]
      rw [getLsbD_setSlice _ _ _ _ _ (by omega)]
      simp only [show ¬(56 ≤ 16 + i ∧ 16 + i < 56 + 8) by omega, ↓reduceIte]
      rw [getLsbD_setSlice _ _ _ _ _ (by omega)]
      simp only [show ¬(32 ≤ 16 + i ∧ 16 + i < 32 + 8) by omega, ↓reduceIte]
      rw [getLsbD_setSlice _ _ _ _ _ (by omega)]
      simp only [show 16 ≤ 16 + i ∧ 16 + i < 16 + 16 by omega, and_self, ↓reduceIte,
        Nat.add_sub_cancel_left, BitVec.getLsbD_extractLsb', h16, decide_true,
        show i < 32 by omega, Nat.zero_add, Bool.true_and]
    · simp only [h16, ↓reduceIte]
      by_cases h24 : i - 16 < 8
      · simp only [h24, ↓reduceIte, BitVec.getLsbD_extractLsb',
          decide_true, Bool.true_and, d3, d2]
        rw [getLsbD_setSlice _ _ _ _ _ (by omega)]
        simp only [show ¬(56 ≤ 32 + (i - 16) ∧ 32 + (i - 16) < 56 + 8) by omega, ↓reduceIte]
        rw [getLsbD_setSlice _ _ _ _ _ (by omega)]
        simp only [show 32 ≤ 32 + (i - 16) ∧ 32 + (i - 16) < 32 + 8 by omega, and_self, ↓reduceIte,
          Nat.add_sub_cancel_left, BitVec.getLsbD_extractLsb', show i - 16 < 8 by omega,
          decide_true, Bool.true_and, show 16 + (i - 16) < 32 by omega, show i < 32 by omega]
        rw [show 16 + (i - 16) = i by omega]
      · simp only [h24, ↓reduceIte, BitVec.getLsbD_extractLsb', show i - 16 - 8 < 8 by omega,
          decide_true, Bool.true_and, d3]
        rw [getLsbD_setSlice _ _ _ _ _ (by omega)]
        simp only [show 56 ≤ 56 + (i - 16 - 8) ∧ 56 + (i - 16 - 8) < 56 + 8 by omega, and_self, ↓reduceIte,
          Nat.add_sub_cancel_left, BitVec.getLsbD_extractLsb', show i - 16 - 8 < 8 by omega,
          decide_true, Bool.true_and, show 24 + (i - 16 - 8) < 32 by omega, show i < 32 by omega]
        rw [show 24 + (i - 16 - 8) = i by omega]
  have hread_hi : Descriptor_High.Base_High.partial (m := Except (X86.Runtime.Error Empty))
      seg'.descriptor_high = Except.ok (BitVec.extractLsb' 32 32 val) := by
    unfold Descriptor_High.Base_High.partial
    simp [seg', X86.Runtime.InitializedBits.readSlice, X86.Runtime.InitializedBits.ofValue,
      x86_runtime, pure, Except.pure, hbh]
  have hread_lo : Segment_Descriptor.Base.partial (m := Except (X86.Runtime.Error Empty))
      seg'.descriptor = Except.ok (BitVec.extractLsb' 0 32 val) := by
    unfold Segment_Descriptor.Base.partial
    simp [seg', X86.Runtime.InitializedBits.readSlice, X86.Runtime.InitializedBits.ofValue,
      x86_runtime, bind, pure, Except.bind, Except.pure, hbl]
  unfold Get_Segment_Base
  simp only [hread_hi, hread_lo, bind, pure, Except.bind, Except.pure, x86_runtime]
  congr 1
  apply BitVec.eq_of_toNat_eq
  have hlt := val.isLt
  simp only [BitVec.extractLsb', BitVec.toNat_ofNat,
    Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, Nat.pow_zero, Nat.div_one]
  have hdiv : val.toNat / 2 ^ 32 < 2 ^ 32 := by omega
  rw [Nat.mod_eq_of_lt hdiv]
  have hsum : val.toNat / 2 ^ 32 * 2 ^ 32 + val.toNat % 2 ^ 32 = val.toNat := by
    rw [Nat.mul_comm]; exact Nat.div_add_mod val.toNat (2 ^ 32)
  rw [hsum, Nat.mod_eq_of_lt hlt]

end Harness.Proofs.KernelSupport.TrapsPio
