import Kernel.Proofs.NmiContext

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.Nmi
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

open Kernel.Spec.Guarantees.Definitions DescriptorRead

variable {s : BusCpu}

omit [Kernel.Proofs.NetworkConfig] in
theorem restore_slice (x : Addr) (i n : Nat) :
    Runtime.setSlice x i n (x.extractLsb' i n) = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  rw [getLsbD_setSlice _ _ _ _ _ hk]
  split
  · rename_i h
    rw [BitVec.getLsbD_extractLsb',decide_eq_true (show k-i < n by omega),Bool.true_and,
      Nat.add_sub_cancel' h.1]
  · rfl

omit [Kernel.Proofs.NetworkConfig] in
theorem setCF (s : BusCpu) : (RFLAGS.setCF (RFLAGS_Type.CF s.RFLAGS)).run s = (.ok (),s) := by
  change (Except.ok (ε := Runtime.Error X86.Exception) (),
    {s with RFLAGS := Runtime.setSlice s.RFLAGS 0 1 (RFLAGS_Type.CF s.RFLAGS)}) = _
  rw [RFLAGS_Type.CF,restore_slice]

omit [Kernel.Proofs.NetworkConfig] in
theorem setPF (s : BusCpu) : (RFLAGS.setPF (RFLAGS_Type.PF s.RFLAGS)).run s = (.ok (),s) := by
  change (Except.ok (ε := Runtime.Error X86.Exception) (),
    {s with RFLAGS := Runtime.setSlice s.RFLAGS 2 1 (RFLAGS_Type.PF s.RFLAGS)}) = _
  rw [RFLAGS_Type.PF,restore_slice]

omit [Kernel.Proofs.NetworkConfig] in
theorem setAF (s : BusCpu) : (RFLAGS.setAF (RFLAGS_Type.AF s.RFLAGS)).run s = (.ok (),s) := by
  change (Except.ok (ε := Runtime.Error X86.Exception) (),
    {s with RFLAGS := Runtime.setSlice s.RFLAGS 4 1 (RFLAGS_Type.AF s.RFLAGS)}) = _
  rw [RFLAGS_Type.AF,restore_slice]

omit [Kernel.Proofs.NetworkConfig] in
theorem setZF (s : BusCpu) : (RFLAGS.setZF (RFLAGS_Type.ZF s.RFLAGS)).run s = (.ok (),s) := by
  change (Except.ok (ε := Runtime.Error X86.Exception) (),
    {s with RFLAGS := Runtime.setSlice s.RFLAGS 6 1 (RFLAGS_Type.ZF s.RFLAGS)}) = _
  rw [RFLAGS_Type.ZF,restore_slice]

omit [Kernel.Proofs.NetworkConfig] in
theorem setSF (s : BusCpu) : (RFLAGS.setSF (RFLAGS_Type.SF s.RFLAGS)).run s = (.ok (),s) := by
  change (Except.ok (ε := Runtime.Error X86.Exception) (),
    {s with RFLAGS := Runtime.setSlice s.RFLAGS 7 1 (RFLAGS_Type.SF s.RFLAGS)}) = _
  rw [RFLAGS_Type.SF,restore_slice]

omit [Kernel.Proofs.NetworkConfig] in
theorem setTF (s : BusCpu) : (RFLAGS.setTF (RFLAGS_Type.TF s.RFLAGS)).run s = (.ok (),s) := by
  change (Except.ok (ε := Runtime.Error X86.Exception) (),
    {s with RFLAGS := Runtime.setSlice s.RFLAGS 8 1 (RFLAGS_Type.TF s.RFLAGS)}) = _
  rw [RFLAGS_Type.TF,restore_slice]

omit [Kernel.Proofs.NetworkConfig] in
theorem setDF (s : BusCpu) : (RFLAGS.setDF (RFLAGS_Type.DF s.RFLAGS)).run s = (.ok (),s) := by
  change (Except.ok (ε := Runtime.Error X86.Exception) (),
    {s with RFLAGS := Runtime.setSlice s.RFLAGS 10 1 (RFLAGS_Type.DF s.RFLAGS)}) = _
  rw [RFLAGS_Type.DF,restore_slice]

omit [Kernel.Proofs.NetworkConfig] in
theorem setOF (s : BusCpu) : (RFLAGS.setOF (RFLAGS_Type.OF s.RFLAGS)).run s = (.ok (),s) := by
  change (Except.ok (ε := Runtime.Error X86.Exception) (),
    {s with RFLAGS := Runtime.setSlice s.RFLAGS 11 1 (RFLAGS_Type.OF s.RFLAGS)}) = _
  rw [RFLAGS_Type.OF,restore_slice]

omit [Kernel.Proofs.NetworkConfig] in
theorem setNT (s : BusCpu) : (RFLAGS.setNT (RFLAGS_Type.NT s.RFLAGS)).run s = (.ok (),s) := by
  change (Except.ok (ε := Runtime.Error X86.Exception) (),
    {s with RFLAGS := Runtime.setSlice s.RFLAGS 14 1 (RFLAGS_Type.NT s.RFLAGS)}) = _
  rw [RFLAGS_Type.NT,restore_slice]

omit [Kernel.Proofs.NetworkConfig] in
theorem setRF (s : BusCpu) : (RFLAGS.setRF (RFLAGS_Type.RF s.RFLAGS)).run s = (.ok (),s) := by
  change (Except.ok (ε := Runtime.Error X86.Exception) (),
    {s with RFLAGS := Runtime.setSlice s.RFLAGS 16 1 (RFLAGS_Type.RF s.RFLAGS)}) = _
  rw [RFLAGS_Type.RF,restore_slice]

omit [Kernel.Proofs.NetworkConfig] in
theorem setAC (s : BusCpu) : (RFLAGS.setAC (RFLAGS_Type.AC s.RFLAGS)).run s = (.ok (),s) := by
  change (Except.ok (ε := Runtime.Error X86.Exception) (),
    {s with RFLAGS := Runtime.setSlice s.RFLAGS 18 1 (RFLAGS_Type.AC s.RFLAGS)}) = _
  rw [RFLAGS_Type.AC,restore_slice]

omit [Kernel.Proofs.NetworkConfig] in
theorem setID (s : BusCpu) : (RFLAGS.setID (RFLAGS_Type.ID s.RFLAGS)).run s = (.ok (),s) := by
  change (Except.ok (ε := Runtime.Error X86.Exception) (),
    {s with RFLAGS := Runtime.setSlice s.RFLAGS 21 1 (RFLAGS_Type.ID s.RFLAGS)}) = _
  rw [RFLAGS_Type.ID,restore_slice]

omit [Kernel.Proofs.NetworkConfig] in
theorem setIF (s : BusCpu) : (RFLAGS.setIF (RFLAGS_Type.IF s.RFLAGS)).run s = (.ok (),s) := by
  change (Except.ok (ε := Runtime.Error X86.Exception) (),
    {s with RFLAGS := Runtime.setSlice s.RFLAGS 9 1 (RFLAGS_Type.IF s.RFLAGS)}) = _
  rw [RFLAGS_Type.IF,restore_slice]

omit [Kernel.Proofs.NetworkConfig] in
theorem setIOPL (s : BusCpu) : (RFLAGS.setIOPL (RFLAGS_Type.IOPL s.RFLAGS)).run s = (.ok (),s) := by
  change (Except.ok (ε := Runtime.Error X86.Exception) (),
    {s with RFLAGS := Runtime.setSlice s.RFLAGS 12 2 (RFLAGS_Type.IOPL s.RFLAGS)}) = _
  rw [RFLAGS_Type.IOPL,restore_slice]

omit [Kernel.Proofs.NetworkConfig] in
theorem setVIF (s : BusCpu) : (RFLAGS.setVIF (RFLAGS_Type.VIF s.RFLAGS)).run s = (.ok (),s) := by
  change (Except.ok (ε := Runtime.Error X86.Exception) (),
    {s with RFLAGS := Runtime.setSlice s.RFLAGS 19 1 (RFLAGS_Type.VIF s.RFLAGS)}) = _
  rw [RFLAGS_Type.VIF,restore_slice]

omit [Kernel.Proofs.NetworkConfig] in
theorem setVIP (s : BusCpu) : (RFLAGS.setVIP (RFLAGS_Type.VIP s.RFLAGS)).run s = (.ok (),s) := by
  change (Except.ok (ε := Runtime.Error X86.Exception) (),
    {s with RFLAGS := Runtime.setSlice s.RFLAGS 20 1 (RFLAGS_Type.VIP s.RFLAGS)}) = _
  rw [RFLAGS_Type.VIP,restore_slice]

structure Flags (s : BusCpu) : Prop where
  tf : RFLAGS_Type.TF s.RFLAGS = 0
  masked : RFLAGS_Type.IF s.RFLAGS = 0
  rf : RFLAGS_Type.RF s.RFLAGS = 0
  vm : RFLAGS_Type.VM s.RFLAGS = 0
  nt : RFLAGS_Type.NT s.RFLAGS = 0

theorem flags {w e b} (h : CpuBoundary w e b) (extra : ContextAt e b) : Flags (input e b) :=
  ⟨h.run.tf.1,h.masked,h.run.rf.1,Context.vm extra,Context.nt extra⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem Flags.of_eq {t : BusCpu} (h : Flags s) (hf : t.RFLAGS = s.RFLAGS) : Flags t :=
  ⟨hf ▸ h.tf,hf ▸ h.masked,hf ▸ h.rf,hf ▸ h.vm,hf ▸ h.nt⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem Flags.clearTF (h : Flags s) : (RFLAGS.setTF 0).run s = (.ok (),s) := by
  rw [← h.tf]
  exact setTF s

omit [Kernel.Proofs.NetworkConfig] in
theorem Flags.clearIF (h : Flags s) : (RFLAGS.setIF 0).run s = (.ok (),s) := by
  rw [← h.masked]
  exact setIF s

omit [Kernel.Proofs.NetworkConfig] in
theorem Flags.clearRF (h : Flags s) : (RFLAGS.setRF 0).run s = (.ok (),s) := by
  rw [← h.rf]
  exact setRF s

omit [Kernel.Proofs.NetworkConfig] in
theorem Flags.clearVM (h : Flags s) : (RFLAGS.setVM 0).run s = (.ok (),s) := by
  rw [← h.vm]
  change (Except.ok (ε := Runtime.Error X86.Exception) (),
    {s with RFLAGS := Runtime.setSlice s.RFLAGS 17 1 (RFLAGS_Type.VM s.RFLAGS)}) = _
  rw [RFLAGS_Type.VM,restore_slice]

omit [Kernel.Proofs.NetworkConfig] in
theorem Flags.clearNT (h : Flags s) : (RFLAGS.setNT 0).run s = (.ok (),s) := by
  rw [← h.nt]
  exact setNT s

omit [Kernel.Proofs.NetworkConfig] in
theorem iopl (s : BusCpu) : RFLAGS.IOPL.run s = (.ok (RFLAGS_Type.IOPL s.RFLAGS),s) := rfl

omit [Kernel.Proofs.NetworkConfig] in
theorem allowed (f : Addr) : decide ((0 : Int) ≤ Runtime.Unsigned (RFLAGS_Type.IOPL f)) = true :=
  decide_eq_true (Int.natCast_nonneg _)

omit [Kernel.Proofs.NetworkConfig] in
theorem fred [inst : Bindings] (hc : EntryCore inst s) : CR4.FRED.run s = (.ok 0,s) := by
  change (Except.ok (ε := Runtime.Error X86.Exception) (CR4_Type.FRED s.CR4),s) = _
  rw [hc.machine.cr4]; rfl

omit [Kernel.Proofs.NetworkConfig] in
theorem cet [inst : Bindings] (hc : EntryCore inst s) : CR4.CET.run s = (.ok 0,s) := by
  change (Except.ok (ε := Runtime.Error X86.Exception) (CR4_Type.CET s.CR4),s) = _
  rw [hc.machine.cr4]; rfl

omit [Kernel.Proofs.NetworkConfig] in
theorem shadow [inst : Bindings] (hc : EntryCore inst s) :
    (CET.Is_Shadow_Stack_Enabled 0).run s = (.ok false,s) := by
  unfold CET.Is_Shadow_Stack_Enabled
  spec_run [CR4.CET => cet hc]

omit [Kernel.Proofs.NetworkConfig] in
theorem endbranch [inst : Bindings] (hc : EntryCore inst s) :
    (Is_End_Branch_Enabled 0).run s = (.ok false,s) := by
  unfold Is_End_Branch_Enabled
  spec_run [CR4.CET => cet hc]

end Kernel.Proofs.Direct.Nmi
