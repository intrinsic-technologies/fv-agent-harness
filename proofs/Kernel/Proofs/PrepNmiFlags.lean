import Kernel.Proofs.PrepNmiBase
import Kernel.Proofs.NmiFlags
import X86Proofs.Program.ReadWrite.RepString

namespace Kernel.Proofs.Direct.PrepNmi
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

open Kernel.Spec.Guarantees.Definitions DescriptorRead

variable {s : Cpu}

open Nmi (restore_slice)
abbrev Action (α : Type) := Runtime.SpecM X86.Exception Cpu α

def clean (f : Addr) := Runtime.setSlice f 16 1 0

theorem clean_bit (f : Addr) (j : Nat) (hj : j ≠ 16) :
    (clean f).extractLsb' j 1 = f.extractLsb' j 1 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have : i = 0 := by omega
  subst i
  simp only [clean,BitVec.getLsbD_extractLsb',Nat.add_zero,getLsbD_setSlice_one _ _ _ _ hj]

theorem clean_zero (f : Addr) : (clean f).extractLsb' 16 1 = 0 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have : i = 0 := by omega
  subst i
  simp only [clean,BitVec.getLsbD_extractLsb',Nat.add_zero,
    getLsbD_setSlice_one_self _ _ _ (by decide : 16 < 64)]
  rfl

theorem clean_eq {x : Addr} (h : x.extractLsb' 16 1 = 0) : clean x = x := by
  unfold clean
  rw [← h, restore_slice]

theorem clean_restore (x : Addr) :
    Runtime.setSlice (clean x) 16 1 (x.extractLsb' 16 1) = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  by_cases h : i = 16
  · subst i
    rw [getLsbD_setSlice_one_self _ _ _ (by decide)]
    simp
  · rw [getLsbD_setSlice_one _ _ _ _ h, clean,getLsbD_setSlice_one _ _ _ _ h]

theorem clean_mask (x : Addr) : clean x = x &&& ~~~RF_MASK := by
  have mask : ∀ i : Fin 64, RF_MASK.getLsbD i.val = decide (i.val = 16) := by decide
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have m : RF_MASK.getLsbD i = decide (i = 16) := mask ⟨i,hi⟩
  rw [BitVec.getLsbD_and,BitVec.getLsbD_not,m,clean]
  by_cases he : i = 16
  · subst i
    rw [getLsbD_setSlice_one_self _ _ _ hi]
    simp
  · rw [getLsbD_setSlice_one _ _ _ _ he]
    simp [hi,he]

theorem clean_saved (b : Cpu) : clean (expectedNmiSavedRflags b) = clean b.RFLAGS := by
  rw [clean_mask,clean_mask]
  unfold expectedNmiSavedRflags
  split
  · have or_mask (x : Addr) : (x ||| RF_MASK) &&& ~~~RF_MASK = x &&& ~~~RF_MASK := by
      unfold RF_MASK
      bv_kernel
    exact or_mask b.RFLAGS
  · rfl

theorem setCF (s : Cpu) : (RFLAGS.setCF (RFLAGS_Type.CF s.RFLAGS)).run s = (.ok (),s) := by
  change (Except.ok (ε := Runtime.Error X86.Exception) (),
    {s with RFLAGS := Runtime.setSlice s.RFLAGS 0 1 (RFLAGS_Type.CF s.RFLAGS)}) = _
  rw [RFLAGS_Type.CF,restore_slice]

theorem setPF (s : Cpu) : (RFLAGS.setPF (RFLAGS_Type.PF s.RFLAGS)).run s = (.ok (),s) := by
  change (Except.ok (ε := Runtime.Error X86.Exception) (),
    {s with RFLAGS := Runtime.setSlice s.RFLAGS 2 1 (RFLAGS_Type.PF s.RFLAGS)}) = _
  rw [RFLAGS_Type.PF,restore_slice]

theorem setAF (s : Cpu) : (RFLAGS.setAF (RFLAGS_Type.AF s.RFLAGS)).run s = (.ok (),s) := by
  change (Except.ok (ε := Runtime.Error X86.Exception) (),
    {s with RFLAGS := Runtime.setSlice s.RFLAGS 4 1 (RFLAGS_Type.AF s.RFLAGS)}) = _
  rw [RFLAGS_Type.AF,restore_slice]

theorem setZF (s : Cpu) : (RFLAGS.setZF (RFLAGS_Type.ZF s.RFLAGS)).run s = (.ok (),s) := by
  change (Except.ok (ε := Runtime.Error X86.Exception) (),
    {s with RFLAGS := Runtime.setSlice s.RFLAGS 6 1 (RFLAGS_Type.ZF s.RFLAGS)}) = _
  rw [RFLAGS_Type.ZF,restore_slice]

theorem setSF (s : Cpu) : (RFLAGS.setSF (RFLAGS_Type.SF s.RFLAGS)).run s = (.ok (),s) := by
  change (Except.ok (ε := Runtime.Error X86.Exception) (),
    {s with RFLAGS := Runtime.setSlice s.RFLAGS 7 1 (RFLAGS_Type.SF s.RFLAGS)}) = _
  rw [RFLAGS_Type.SF,restore_slice]

theorem setTF (s : Cpu) : (RFLAGS.setTF (RFLAGS_Type.TF s.RFLAGS)).run s = (.ok (),s) := by
  change (Except.ok (ε := Runtime.Error X86.Exception) (),
    {s with RFLAGS := Runtime.setSlice s.RFLAGS 8 1 (RFLAGS_Type.TF s.RFLAGS)}) = _
  rw [RFLAGS_Type.TF,restore_slice]

theorem setDF (s : Cpu) : (RFLAGS.setDF (RFLAGS_Type.DF s.RFLAGS)).run s = (.ok (),s) := by
  change (Except.ok (ε := Runtime.Error X86.Exception) (),
    {s with RFLAGS := Runtime.setSlice s.RFLAGS 10 1 (RFLAGS_Type.DF s.RFLAGS)}) = _
  rw [RFLAGS_Type.DF,restore_slice]

theorem setOF (s : Cpu) : (RFLAGS.setOF (RFLAGS_Type.OF s.RFLAGS)).run s = (.ok (),s) := by
  change (Except.ok (ε := Runtime.Error X86.Exception) (),
    {s with RFLAGS := Runtime.setSlice s.RFLAGS 11 1 (RFLAGS_Type.OF s.RFLAGS)}) = _
  rw [RFLAGS_Type.OF,restore_slice]

theorem setNT (s : Cpu) : (RFLAGS.setNT (RFLAGS_Type.NT s.RFLAGS)).run s = (.ok (),s) := by
  change (Except.ok (ε := Runtime.Error X86.Exception) (),
    {s with RFLAGS := Runtime.setSlice s.RFLAGS 14 1 (RFLAGS_Type.NT s.RFLAGS)}) = _
  rw [RFLAGS_Type.NT,restore_slice]

theorem setAC (s : Cpu) : (RFLAGS.setAC (RFLAGS_Type.AC s.RFLAGS)).run s = (.ok (),s) := by
  change (Except.ok (ε := Runtime.Error X86.Exception) (),
    {s with RFLAGS := Runtime.setSlice s.RFLAGS 18 1 (RFLAGS_Type.AC s.RFLAGS)}) = _
  rw [RFLAGS_Type.AC,restore_slice]

theorem setID (s : Cpu) : (RFLAGS.setID (RFLAGS_Type.ID s.RFLAGS)).run s = (.ok (),s) := by
  change (Except.ok (ε := Runtime.Error X86.Exception) (),
    {s with RFLAGS := Runtime.setSlice s.RFLAGS 21 1 (RFLAGS_Type.ID s.RFLAGS)}) = _
  rw [RFLAGS_Type.ID,restore_slice]

theorem setIF (s : Cpu) : (RFLAGS.setIF (RFLAGS_Type.IF s.RFLAGS)).run s = (.ok (),s) := by
  change (Except.ok (ε := Runtime.Error X86.Exception) (),
    {s with RFLAGS := Runtime.setSlice s.RFLAGS 9 1 (RFLAGS_Type.IF s.RFLAGS)}) = _
  rw [RFLAGS_Type.IF,restore_slice]

theorem setIOPL (s : Cpu) : (RFLAGS.setIOPL (RFLAGS_Type.IOPL s.RFLAGS)).run s = (.ok (),s) := by
  change (Except.ok (ε := Runtime.Error X86.Exception) (),
    {s with RFLAGS := Runtime.setSlice s.RFLAGS 12 2 (RFLAGS_Type.IOPL s.RFLAGS)}) = _
  rw [RFLAGS_Type.IOPL,restore_slice]

theorem setVIF (s : Cpu) : (RFLAGS.setVIF (RFLAGS_Type.VIF s.RFLAGS)).run s = (.ok (),s) := by
  change (Except.ok (ε := Runtime.Error X86.Exception) (),
    {s with RFLAGS := Runtime.setSlice s.RFLAGS 19 1 (RFLAGS_Type.VIF s.RFLAGS)}) = _
  rw [RFLAGS_Type.VIF,restore_slice]

theorem setVIP (s : Cpu) : (RFLAGS.setVIP (RFLAGS_Type.VIP s.RFLAGS)).run s = (.ok (),s) := by
  change (Except.ok (ε := Runtime.Error X86.Exception) (),
    {s with RFLAGS := Runtime.setSlice s.RFLAGS 20 1 (RFLAGS_Type.VIP s.RFLAGS)}) = _
  rw [RFLAGS_Type.VIP,restore_slice]

theorem savedCF (s : Cpu) (x : Addr) (h : clean x = s.RFLAGS) :
    (RFLAGS.setCF (RFLAGS_Type.CF x)).run s = (.ok (),s) := by
  have eq : RFLAGS_Type.CF s.RFLAGS = RFLAGS_Type.CF x := by
    rw [← h]; exact clean_bit x 0 (by decide)
  rw [← eq]; exact setCF s

theorem savedPF (s : Cpu) (x : Addr) (h : clean x = s.RFLAGS) :
    (RFLAGS.setPF (RFLAGS_Type.PF x)).run s = (.ok (),s) := by
  have eq : RFLAGS_Type.PF s.RFLAGS = RFLAGS_Type.PF x := by
    rw [← h]; exact clean_bit x 2 (by decide)
  rw [← eq]; exact setPF s

theorem savedAF (s : Cpu) (x : Addr) (h : clean x = s.RFLAGS) :
    (RFLAGS.setAF (RFLAGS_Type.AF x)).run s = (.ok (),s) := by
  have eq : RFLAGS_Type.AF s.RFLAGS = RFLAGS_Type.AF x := by
    rw [← h]; exact clean_bit x 4 (by decide)
  rw [← eq]; exact setAF s

theorem savedZF (s : Cpu) (x : Addr) (h : clean x = s.RFLAGS) :
    (RFLAGS.setZF (RFLAGS_Type.ZF x)).run s = (.ok (),s) := by
  have eq : RFLAGS_Type.ZF s.RFLAGS = RFLAGS_Type.ZF x := by
    rw [← h]; exact clean_bit x 6 (by decide)
  rw [← eq]; exact setZF s

theorem savedSF (s : Cpu) (x : Addr) (h : clean x = s.RFLAGS) :
    (RFLAGS.setSF (RFLAGS_Type.SF x)).run s = (.ok (),s) := by
  have eq : RFLAGS_Type.SF s.RFLAGS = RFLAGS_Type.SF x := by
    rw [← h]; exact clean_bit x 7 (by decide)
  rw [← eq]; exact setSF s

theorem savedTF (s : Cpu) (x : Addr) (h : clean x = s.RFLAGS) :
    (RFLAGS.setTF (RFLAGS_Type.TF x)).run s = (.ok (),s) := by
  have eq : RFLAGS_Type.TF s.RFLAGS = RFLAGS_Type.TF x := by
    rw [← h]; exact clean_bit x 8 (by decide)
  rw [← eq]; exact setTF s

theorem savedDF (s : Cpu) (x : Addr) (h : clean x = s.RFLAGS) :
    (RFLAGS.setDF (RFLAGS_Type.DF x)).run s = (.ok (),s) := by
  have eq : RFLAGS_Type.DF s.RFLAGS = RFLAGS_Type.DF x := by
    rw [← h]; exact clean_bit x 10 (by decide)
  rw [← eq]; exact setDF s

theorem savedOF (s : Cpu) (x : Addr) (h : clean x = s.RFLAGS) :
    (RFLAGS.setOF (RFLAGS_Type.OF x)).run s = (.ok (),s) := by
  have eq : RFLAGS_Type.OF s.RFLAGS = RFLAGS_Type.OF x := by
    rw [← h]; exact clean_bit x 11 (by decide)
  rw [← eq]; exact setOF s

theorem savedNT (s : Cpu) (x : Addr) (h : clean x = s.RFLAGS) :
    (RFLAGS.setNT (RFLAGS_Type.NT x)).run s = (.ok (),s) := by
  have eq : RFLAGS_Type.NT s.RFLAGS = RFLAGS_Type.NT x := by
    rw [← h]; exact clean_bit x 14 (by decide)
  rw [← eq]; exact setNT s

def withFlags (s : Cpu) (x : Addr) : Cpu := {s with RFLAGS := x}

theorem savedRF (s : Cpu) (x : Addr) (h : clean x = s.RFLAGS) :
    (RFLAGS.setRF (RFLAGS_Type.RF x)).run s = (.ok (),withFlags s x) := by
  change (Except.ok (ε := Runtime.Error X86.Exception) (),
    withFlags s (Runtime.setSlice s.RFLAGS 16 1 (x.extractLsb' 16 1))) = _
  rw [← h,clean_restore]

theorem clearRF (s : Cpu) :
    (RFLAGS.setRF 0).run s = (.ok (),clearResumeFlag s) := rfl

structure Flags (s : Cpu) : Prop where
  tf : RFLAGS_Type.TF s.RFLAGS = 0
  masked : RFLAGS_Type.IF s.RFLAGS = 0
  vm : RFLAGS_Type.VM s.RFLAGS = 0
  nt : RFLAGS_Type.NT s.RFLAGS = 0

theorem Flags.of_eq {t : Cpu} (h : Flags s) (hf : t.RFLAGS = s.RFLAGS) : Flags t :=
  ⟨hf ▸ h.tf,hf ▸ h.masked,hf ▸ h.vm,hf ▸ h.nt⟩

theorem Flags.clean (h : Flags s) : Flags (clearResumeFlag s) :=
  ⟨(clean_bit _ _ (by decide : 8 ≠ 16)).trans h.tf,(clean_bit _ _ (by decide : 9 ≠ 16)).trans h.masked,
   (clean_bit _ _ (by decide : 17 ≠ 16)).trans h.vm,(clean_bit _ _ (by decide : 14 ≠ 16)).trans h.nt⟩

theorem Flags.clearTF (h : Flags s) : (RFLAGS.setTF 0).run s = (.ok (),s) := by
  rw [← h.tf]
  exact setTF s

theorem Flags.clearIF (h : Flags s) : (RFLAGS.setIF 0).run s = (.ok (),s) := by
  rw [← h.masked]
  exact setIF s

theorem Flags.clearVM (h : Flags s) : (RFLAGS.setVM 0).run s = (.ok (),s) := by
  rw [← h.vm]
  change (Except.ok (ε := Runtime.Error X86.Exception) (),
    {s with RFLAGS := Runtime.setSlice s.RFLAGS 17 1 (RFLAGS_Type.VM s.RFLAGS)}) = _
  rw [RFLAGS_Type.VM,restore_slice]

theorem Flags.clearNT (h : Flags s) : (RFLAGS.setNT 0).run s = (.ok (),s) := by
  rw [← h.nt]
  exact setNT s

theorem iopl (s : Cpu) : RFLAGS.IOPL.run s = (.ok (RFLAGS_Type.IOPL s.RFLAGS),s) := rfl

theorem allowed (f : Addr) : decide ((0 : Int) ≤ Runtime.Unsigned (RFLAGS_Type.IOPL f)) = true :=
  decide_eq_true (Int.natCast_nonneg _)

end Kernel.Proofs.Direct.PrepNmi
