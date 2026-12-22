import Kernel.Proofs.UserAccessPath

namespace Kernel.Proofs.Direct.UserAccess

open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Walk
open scoped X86.Machine.Hardware X86.Runtime.Syntax
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 7000000
set_option pp.maxSteps 420

def kernelResult (l : Address_Translation) (p : Addr) (access : Memory_Access_Type) (device : Bool) :
    Except Fault Translation :=
  if device then
    if access == .Memory_Execute then .error (pf l.linear_address access false)
    else .ok (UcWalk.raw l p)
  else .ok (translated l p)

theorem kernelWalk [inst : Bindings] {s : BusCpu} (hc : Controls inst s)
    {l : Address_Translation} (hu : User l) (access : Memory_Access_Type) {p : Addr} {device : Bool}
    (path : KernelPath s.external.ram s.CR3 l.linear_address p device) :
    (Translate_With_4Level_Paging l access false).run s = (kernelResult l p access device,s) := by
  have parts : s.CR3.toNat % 4096 = 0 ∧ ∃ a b c d,
      WordAt s.external.ram (slot s.CR3 (index l.linear_address 39)) a ∧ SlotSupervisor.parent a ∧
      WordAt s.external.ram (slot a (index l.linear_address 30)) b ∧ Walk.control b ∧
      WordAt s.external.ram (slot b (index l.linear_address 21)) c ∧ Walk.control c ∧
      WordAt s.external.ram (slot c (index l.linear_address 12)) d ∧
      (if device then UcWalk.leaf d else clean d) ∧
      target d l.linear_address = p ∧
      (slot s.CR3 (index l.linear_address 39)).toNat + 8 ≤ statusPort.toNat ∧
      (slot a (index l.linear_address 30)).toNat + 8 ≤ statusPort.toNat ∧
      (slot b (index l.linear_address 21)).toNat + 8 ≤ statusPort.toNat ∧
      (slot c (index l.linear_address 12)).toNat + 8 ≤ statusPort.toNat := by
    cases device
    · change SlotSupervisor.Path _ _ _ _ at path
      exact ⟨path.root,path.levels⟩
    · change SlotUc.Path _ _ _ _ at path
      exact ⟨path.root,path.levels⟩
  obtain ⟨root,a,b,c,d,ha,ca,hb,cb,hc',cc,hd,cd,rfl,sa,sb,sc,sd⟩ := parts
  have fa := ca.fields
  have fb := cb.fields
  have fc := cc.fields
  have read0 := ptw s hc.smrr l.linear_address _ 0 .PML4E sa ha
  have read1 := ptw s hc.smrr l.linear_address _ 0 .PDPTE sb hb
  have read2 := ptw s hc.smrr l.linear_address _ 0 .PDE sc hc'
  have read3 := ptw s hc.smrr l.linear_address _ 0 .PTE sd hd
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
    fa.ps,BitVec.reduceBEq,Bool.false_eq_true,↓reduceIte]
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
    BitVec.reduceBEq,bool_no,Bool.false_eq_true,↓reduceIte]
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
  have deny (x : Bool) : strictAnd false x = false := by cases x <;> rfl
  simp -zeta only [Level_5_Or_4_Paging_PDPTE_PD_Type.A,fb.a,Level_5_Or_4_Paging_PDPTE_PD_Type.PCD,fb.pcd,
    Level_5_Or_4_Paging_PDPTE_PD_Type.PWT,fb.pwt,Level_5_Or_4_Paging_PDPTE_PD_Type.RW,fb.rw,
    Level_5_Or_4_Paging_PDPTE_PD_Type.PS,fb.ps,Level_5_Or_4_Paging_PDPTE_PD_Type.US,fb.us,
    BitVec.reduceBEq,bool_no,deny,Bool.false_eq_true,↓reduceIte]
  spec_bind_with z12
  spec_bind_with z3
  spec_bind_with read2
  simp only [Level_5_Or_4_Paging_PDE_Type.P,fc.p,BitVec.reduceBEq,Bool.false_eq_true,↓reduceIte]
  spec_bind_with get_s
  spec_bind_with max
  spec_bind_with (fits_run s hc.width cc.1)
  simp only [hc.nxe,Level_5_Or_4_Paging_PDE_Type.XD,fc.xd,
    BitVec.reduceBEq,Bool.not_true,bool_no]
  spec_bind_with early
  simp only [Level_5_Or_4_Paging_PDE_Type.A,fc.a,Level_5_Or_4_Paging_PDE_Type.PCD,fc.pcd,
    Level_5_Or_4_Paging_PDE_Type.PWT,fc.pwt,Level_5_Or_4_Paging_PDE_Type.RW,fc.rw,
    Level_5_Or_4_Paging_PDE_Type.PS,fc.ps,BitVec.reduceBEq,
    bool_no,Bool.false_eq_true,↓reduceIte]
  spec_bind_with z12
  spec_bind_with z3
  spec_bind_with read3
  have present : d.extractLsb' 0 1 = 1 := by
    cases device
    · exact (show clean d from cd).fields.p
    · exact (show UcWalk.leaf d from cd).fields.p
  simp only [Level_5_Or_4_Paging_PTE_Type.P,present,BitVec.reduceBEq,Bool.false_eq_true,↓reduceIte]
  spec_bind_with get_s
  spec_bind_with max
  cases device
  · change clean d at cd
    have fd := cd.fields
    spec_bind_with (fits_run s hc.width cd.1)
    simp only [hc.nxe,Level_5_Or_4_Paging_PTE_Type.XD,fd.xd,
      BitVec.reduceBEq,Bool.not_true,bool_no]
    spec_bind_with early
    simp only [Level_5_Or_4_Paging_PTE_Type.A,fd.a,Level_5_Or_4_Paging_PTE_Type.PCD,fd.pcd,
      Level_5_Or_4_Paging_PTE_Type.PWT,fd.pwt,Level_5_Or_4_Paging_PTE_Type.RW,fd.rw,
      BitVec.reduceBEq,
      bool_no,Bool.false_eq_true,↓reduceIte]
    spec_bind_with z12
    spec_bind_with get_s
    simp only [Level_5_Or_4_Paging_PTE_Type.PAT,fd.ps,hc.nxe,BitVec.reduceBEq,
      show strictOr false false = false by rfl, bool_no]
    spec_bind_with (protect s hc.cr4 l access _)
    spec_bind_with early
    spec_bind_with early
    spec_bind_with early
    by_cases wr : (access == .Memory_Write || access == .Memory_Read_Modify_Write) = true
    · rw [ite_eq_left wr]
      spec_bind_with cet_read
      spec_bind_with (authorize hu (translated l (target d l.linear_address)) access false rfl rfl (by intro eq; contradiction))
      simp only [bitSlice_get_bitVec,Int.reduceToNat,fd.low]
      spec_bind_with (unchanged_ad s _ _ _ _ _)
      rfl
    · rw [ite_eq_right wr]
      spec_bind_with early
      rfl
  · change UcWalk.leaf d at cd
    have fd := cd.fields
    spec_bind_with (cd.fits s hc.width)
    simp only [hc.nxe,Level_5_Or_4_Paging_PTE_Type.XD,fd.xd,
      BitVec.reduceBEq,Bool.not_true,bool_no]
    spec_bind_with early
    simp only [Level_5_Or_4_Paging_PTE_Type.A,fd.a,Level_5_Or_4_Paging_PTE_Type.PCD,fd.pcd,
      Level_5_Or_4_Paging_PTE_Type.PWT,fd.pwt,Level_5_Or_4_Paging_PTE_Type.RW,fd.rw,
      BitVec.reduceBEq,
      bool_no,Bool.false_eq_true,↓reduceIte]
    spec_bind_with z12
    spec_bind_with get_s
    simp only [Level_5_Or_4_Paging_PTE_Type.PAT,fd.pat,hc.nxe,BitVec.reduceBEq,
      show strictOr false false = false by rfl]
    by_cases nx : (access == Memory_Access_Type.Memory_Execute) = true
    · rw [beq_iff_eq] at nx
      subst access
      spec_bind_with (faultCode hc.cr4 hc.nxe hu .Memory_Execute false)
      rfl
    have nx' := Bool.eq_false_iff.mpr nx
    simp only [kernelResult,nx',Bool.false_eq_true,↓reduceIte]
    spec_bind_with (protect s hc.cr4 l access _)
    spec_bind_with early
    spec_bind_with early
    spec_bind_with early
    by_cases wr : (access == .Memory_Write || access == .Memory_Read_Modify_Write) = true
    · rw [ite_eq_left wr]
      spec_bind_with cet_read
      spec_bind_with (authorize hu (UcWalk.raw l (target d l.linear_address)) access false rfl rfl (by intro eq; contradiction))
      simp only [bitSlice_get_bitVec,Int.reduceToNat,fd.low]
      spec_bind_with (UcWalk.ad_set s _ _ _ _ _)
      rfl
    · rw [ite_eq_right wr]
      spec_bind_with early
      rfl

variable [inst : Bindings] {s : BusCpu} {l : Address_Translation}

theorem translateError (h : Walk.Machine inst s) (access : Memory_Access_Type) {err : Fault}
    (he : (Translate_With_4Level_Paging l access false).run s = (.error err,s)) :
    (Translate l access).run s = (.error err,s) := by
  have pae : X86.CR4.PAE.run s = (.ok (1#1),s) := by
    change (Except.ok (s.CR4.extractLsb' 5 1),s) = _
    rw [h.cr4]; rfl
  have la : X86.CR4.LA57.run s = (.ok (0#1),s) := by
    change (Except.ok (s.CR4.extractLsb' 12 1),s) = _
    rw [h.cr4]; rfl
  unfold Translate
  spec_bind_with pae
  spec_bind_with (show (get : Action BusCpu).run s = (.ok s,s) from rfl)
  rw [h.lme]
  spec_bind_with la
  exact specM_bind_run_error _ _ he

theorem absent (h : Walk.Machine inst s) (hu : User l) (access : Memory_Access_Type)
    (path : Absent s.external.ram s.CR3 l.linear_address) :
    (Translate l access).run s = (.error (pf l.linear_address access true),s) :=
  translateError h access (absentWalk h.control hu access path)

theorem kernel (h : Walk.Machine inst s) (hu : User l) (access : Memory_Access_Type)
    {p : Addr} {device : Bool} (path : KernelPath s.external.ram s.CR3 l.linear_address p device) :
    (Translate l access).run s = (.error (pf l.linear_address access false),s) := by
  have pae : X86.CR4.PAE.run s = (.ok (1#1),s) := by
    change (Except.ok (s.CR4.extractLsb' 5 1),s) = _
    rw [h.cr4]; rfl
  have la : X86.CR4.LA57.run s = (.ok (0#1),s) := by
    change (Except.ok (s.CR4.extractLsb' 12 1),s) = _
    rw [h.cr4]; rfl
  have walk := kernelWalk h.control hu access path
  have result : kernelResult l p access device = .error (pf l.linear_address access false) ∨
      ∃ tr, kernelResult l p access device = .ok tr ∧ tr.is_user_mode_address = false := by
    unfold kernelResult
    split
    · split
      · exact Or.inl rfl
      · exact Or.inr ⟨_,rfl,rfl⟩
    · exact Or.inr ⟨_,rfl,rfl⟩
  rcases result with he | ⟨tr,he,hk⟩
  · rw [he] at walk
    exact translateError h access walk
  rw [he] at walk
  unfold Translate
  spec_bind_with pae
  spec_bind_with (show (get : Action BusCpu).run s = (.ok s,s) from rfl)
  rw [h.lme]
  spec_bind_with la
  spec_bind_with walk
  rw [hu.shadow]
  have no : strictAnd false (!tr.is_shadow_stack_address) = false := by
    cases tr.is_shadow_stack_address <;> rfl
  simp only [pure_bind,HAnd.hAnd,AndOp.and,no,Bool.false_eq_true,↓reduceIte]
  exact specM_bind_run_error _ _ (denied h.cr4 h.nxe hu hk access)

end Kernel.Proofs.Direct.UserAccess
