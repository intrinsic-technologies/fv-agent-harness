import Kernel.Proofs.UserAccessPath

namespace Kernel.Proofs.Direct.UserAccess

open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Walk
open scoped X86.Machine.Hardware X86.Runtime.Syntax
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 7000000
set_option pp.maxSteps 420

theorem mappedWalk [inst : Bindings] {s : BusCpu} (hc : Controls inst s)
    {l : Address_Translation} (hu : User l) (access : Memory_Access_Type) {p : Addr}
    (path : Mapped s.external.ram s.CR3 l.linear_address p) :
    (Translate_With_4Level_Paging l access false).run s = (.ok (userTranslation l p),s) := by
  obtain ⟨root,a,b,c,⟨ha,sa⟩,ca,⟨hb,sb⟩,cb,⟨hc',sc⟩,tail⟩ := path
  have fa := ca.fields
  have fb := cb.fields
  have read0 := ptw s hc.smrr l.linear_address _ 0 .PML4E sa ha
  have read1 := ptw s hc.smrr l.linear_address _ 0 .PDPTE sb hb
  have read2 := ptw s hc.smrr l.linear_address _ 0 .PDE sc hc'
  have max := max_read s hc.width
  have early := early_read (inst := inst) s
  obtain ⟨cet,hcet⟩ := hc.cet
  have cet_read := cpuidCETSS_run_any hcet
  have get_s : (get : Action BusCpu).run s = (.ok s,s) := rfl
  have z12 : (Std.Bits.Zero 12 : Action (BitVec 12)).run s = (.ok 0,s) := rfl
  have z3 : (Std.Bits.Zero 3 : Action (BitVec 3)).run s = (.ok 0,s) := rfl
  rw [Translate_With_4Level_Paging]
  spec_bind_with (no_restart s l.linear_address)
  spec_bind_with get_s
  spec_bind_with (show (pure (X86.Runtime.sliceInclusive s.CR3 51 12) :
    Action (BitVec 40)).run s = (.ok (s.CR3.extractLsb' 12 40),s) from rfl)
  spec_bind_with z12
  spec_bind_with z3
  spec_bind_with (root_pcd s root)
  spec_bind_with (root_pwt s root)
  refine (specM_bind_run _ _ (value := 0) (t := s) rfl).trans ?_
  spec_bind_with read0
  simp -zeta only [Level_5_Or_4_Paging_PML4E_Type.P,fa.p,Level_5_Or_4_Paging_PML4E_Type.RESERVED,
    fa.size,BitVec.reduceBEq,Bool.false_eq_true,↓reduceIte]
  spec_bind_with (show (liftM (Std.Bits.Is_Zero (size := 1) 0) : Action Bool).run s =
    (.ok true,s) from rfl)
  spec_bind_with get_s
  spec_bind_with max
  spec_bind_with (fits_run s hc.width ca.1)
  simp -zeta only [hc.nxe,Level_5_Or_4_Paging_PML4E_Type.XD,fa.xd,Level_5_Or_4_Paging_PML4E_Type.RESTART,
    fa.restart,BitVec.reduceBEq,Bool.not_true,HAnd.hAnd,AndOp.and,HOr.hOr,OrOp.or,bool_no,
    Bool.false_eq_true]
  spec_bind_with early
  simp -zeta only [Level_5_Or_4_Paging_PML4E_Type.A,fa.a,Level_5_Or_4_Paging_PML4E_Type.PCD,fa.pcd,
    Level_5_Or_4_Paging_PML4E_Type.PWT,fa.pwt,Level_5_Or_4_Paging_PML4E_Type.RW,fa.rw,
    Level_5_Or_4_Paging_PML4E_Type.US,fa.us,BitVec.reduceBEq,
    bool_no,Bool.false_eq_true,↓reduceIte]
  spec_bind_with z12
  spec_bind_with z3
  spec_bind_with read1
  simp -zeta only [Level_5_Or_4_Paging_PDPTE_PD_Type.P,fb.p,BitVec.reduceBEq,Bool.false_eq_true,↓reduceIte]
  spec_bind_with get_s
  spec_bind_with max
  spec_bind_with (fits_run s hc.width cb.1)
  simp -zeta only [hc.nxe,Level_5_Or_4_Paging_PDPTE_PD_Type.XD,fb.xd,Level_5_Or_4_Paging_PDPTE_PD_Type.RESTART,fb.restart,
    BitVec.reduceBEq,Bool.not_true,bool_no,
    Bool.false_eq_true]
  spec_bind_with early
  simp -zeta only [Level_5_Or_4_Paging_PDPTE_PD_Type.A,fb.a,Level_5_Or_4_Paging_PDPTE_PD_Type.PCD,fb.pcd,
    Level_5_Or_4_Paging_PDPTE_PD_Type.PWT,fb.pwt,Level_5_Or_4_Paging_PDPTE_PD_Type.RW,fb.rw,
    Level_5_Or_4_Paging_PDPTE_PD_Type.US,fb.us,Level_5_Or_4_Paging_PDPTE_PD_Type.PS,fb.size,BitVec.reduceBEq,
    bool_no,Bool.false_eq_true,↓reduceIte]
  spec_bind_with z12
  spec_bind_with z3
  spec_bind_with read2
  rcases tail with ⟨cc,d,⟨hd,sd⟩,cd,rfl⟩ | ⟨cc,rfl⟩
  · have fc := cc.fields
    have fd := cd.fields
    have read3 := ptw s hc.smrr l.linear_address _ 0 .PTE sd hd
    simp only [Level_5_Or_4_Paging_PDE_Type.P,fc.p,BitVec.reduceBEq,Bool.false_eq_true,↓reduceIte]
    spec_bind_with get_s
    spec_bind_with max
    spec_bind_with (fits_run s hc.width cc.1)
    simp only [hc.nxe,Level_5_Or_4_Paging_PDE_Type.XD,fc.xd,Level_5_Or_4_Paging_PDE_Type.RESTART,fc.restart,
      BitVec.reduceBEq,Bool.not_true,bool_no,
      Bool.false_eq_true]
    spec_bind_with early
    simp only [Level_5_Or_4_Paging_PDE_Type.A,fc.a,Level_5_Or_4_Paging_PDE_Type.PCD,fc.pcd,
      Level_5_Or_4_Paging_PDE_Type.PWT,fc.pwt,Level_5_Or_4_Paging_PDE_Type.RW,fc.rw,
      Level_5_Or_4_Paging_PDE_Type.US,fc.us,Level_5_Or_4_Paging_PDE_Type.PS,fc.size,BitVec.reduceBEq,
      bool_no,Bool.false_eq_true,↓reduceIte]
    spec_bind_with z12
    spec_bind_with z3
    spec_bind_with read3
    simp only [Level_5_Or_4_Paging_PTE_Type.P,fd.p,BitVec.reduceBEq,Bool.false_eq_true,↓reduceIte]
    spec_bind_with get_s
    spec_bind_with max
    spec_bind_with (fits_run s hc.width cd.1)
    simp only [hc.nxe,Level_5_Or_4_Paging_PTE_Type.XD,fd.xd,Level_5_Or_4_Paging_PTE_Type.RESTART,fd.restart,
      BitVec.reduceBEq,Bool.not_true,bool_no,
      Bool.false_eq_true]
    spec_bind_with early
    simp only [Level_5_Or_4_Paging_PTE_Type.A,fd.a,Level_5_Or_4_Paging_PTE_Type.PCD,fd.pcd,
      Level_5_Or_4_Paging_PTE_Type.PWT,fd.pwt,Level_5_Or_4_Paging_PTE_Type.RW,fd.rw,
      Level_5_Or_4_Paging_PTE_Type.US,fd.us,
      BitVec.reduceBEq,
      bool_no,Bool.false_eq_true,↓reduceIte]
    spec_bind_with z12
    spec_bind_with get_s
    simp only [Level_5_Or_4_Paging_PTE_Type.PAT,fd.size,hc.nxe,BitVec.reduceBEq,
      show strictOr false false = false by rfl, bool_no]
    spec_bind_with (protectUser s hc.cr4 l access _)
    spec_bind_with early
    spec_bind_with early
    spec_bind_with early
    by_cases wr : (access == .Memory_Write || access == .Memory_Read_Modify_Write) = true
    · rw [ite_eq_left wr]
      spec_bind_with cet_read
      spec_bind_with (authorize hu (userTranslation l (target d l.linear_address)) access true rfl rfl (fun _ => rfl))
      simp only [bitSlice_get_bitVec,Int.reduceToNat,fd.low]
      spec_bind_with (adSmall s _ _ _ _ _)
      rfl
    · rw [ite_eq_right wr]
      spec_bind_with early
      rfl
  · obtain ⟨fc,pat,reserved⟩ := cc.fields
    simp only [Level_5_Or_4_Paging_PDE_Type.P,fc.p,BitVec.reduceBEq,Bool.false_eq_true,↓reduceIte]
    spec_bind_with get_s
    spec_bind_with max
    spec_bind_with (fits_run s hc.width cc.1)
    simp only [hc.nxe,Level_5_Or_4_Paging_PDE_Type.XD,fc.xd,Level_5_Or_4_Paging_PDE_Type.RESTART,fc.restart,
      BitVec.reduceBEq,Bool.not_true,bool_no,
      Bool.false_eq_true]
    spec_bind_with early
    simp only [Level_5_Or_4_Paging_PDE_Type.A,fc.a,Level_5_Or_4_Paging_PDE_Type.RW,fc.rw,
      Level_5_Or_4_Paging_PDE_Type.PS,fc.size,Level_5_Or_4_Paging_PDE_2MB_Page_Type.RESERVED,reserved,BitVec.reduceBEq,
      bool_no,Bool.false_eq_true,↓reduceIte]
    spec_bind_with (show (liftM (Std.Bits.Is_Zero (size := 8) 0) : Action Bool).run s =
      (.ok true,s) from rfl)
    spec_bind_with z12
    spec_bind_with get_s
    simp only [Level_5_Or_4_Paging_PDE_2MB_Page_Type.PAT,pat,
      Level_5_Or_4_Paging_PDE_2MB_Page_Type.US,fc.us,
      Level_5_Or_4_Paging_PDE_2MB_Page_Type.RW,fc.rw,
      Level_5_Or_4_Paging_PDE_2MB_Page_Type.PWT,fc.pwt,
      Level_5_Or_4_Paging_PDE_2MB_Page_Type.PCD,fc.pcd,hc.nxe,BitVec.reduceBEq,
      show strictOr false false = false by rfl, bool_no]
    spec_bind_with (protectUser s hc.cr4 l access _)
    spec_bind_with early
    spec_bind_with early
    by_cases wr : (access == .Memory_Write || access == .Memory_Read_Modify_Write) = true
    · rw [ite_eq_left wr]
      spec_bind_with cet_read
      spec_bind_with (authorize hu (userTranslation l (hugeTarget c l.linear_address)) access true rfl rfl (fun _ => rfl))
      simp only [bitSlice_get_bitVec,Int.reduceToNat,fc.low]
      spec_bind_with (adLarge s _ _ _ _ _)
      rfl
    · rw [ite_eq_right wr]
      spec_bind_with early
      rfl

theorem mapped [inst : Bindings] {s : BusCpu} (h : Walk.Machine inst s)
    {l : Address_Translation} (hu : User l) (access : Memory_Access_Type) {p : Addr}
    (path : Mapped s.external.ram s.CR3 l.linear_address p) (hp : Cache.RamAddress p) :
    (Translate l access).run s = (.ok (userWB l p),s) := by
  have pae : X86.CR4.PAE.run s = (.ok (1#1),s) := by
    change (Except.ok (s.CR4.extractLsb' 5 1),s) = _
    rw [h.cr4]; rfl
  have la : X86.CR4.LA57.run s = (.ok (0#1),s) := by
    change (Except.ok (s.CR4.extractLsb' 12 1),s) = _
    rw [h.cr4]; rfl
  have hm := Cache.get (inst := inst) s h.toFirmware h.env (.ram hp)
  have rights : (Check_Access_Rights_Permission (userTranslation l p) l access).run s =
      (.ok (),s) := by
    unfold Check_Access_Rights_Permission
    spec_bind_with (liftM_run_of_ok hu.priv s)
    spec_bind_with (permission hu (userTranslation l p) access true rfl rfl (fun _ => rfl))
    rfl
  unfold Translate
  spec_bind_with pae
  spec_bind_with (show (get : Action BusCpu).run s = (.ok s,s) from rfl)
  rw [h.lme]
  spec_bind_with la
  spec_bind_with (mappedWalk h.control hu access path)
  rw [hu.shadow]
  spec_bind_with rights
  spec_bind_with (no_ept s)
  spec_bind_with (specM_liftNoSourceException_run _ _ _ _ hm)
  rfl

end Kernel.Proofs.Direct.UserAccess
