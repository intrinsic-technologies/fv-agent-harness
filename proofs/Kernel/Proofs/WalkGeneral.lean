import Kernel.Proofs.WalkPermission

namespace Kernel.Proofs.Direct.Walk.General
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 300000
set_option pp.maxSteps 420

structure Root (x : Addr) : Prop where
  below : x.toNat < 2^46
  p : x.extractLsb' 0 1 = 1
  rw : x.extractLsb' 1 1 = 1
  pwt : x.extractLsb' 3 1 = 0
  pcd : x.extractLsb' 4 1 = 0
  a : x.extractLsb' 5 1 = 1
  ps : x.extractLsb' 7 1 = 0
  restart : x.extractLsb' 11 1 = 0
  xd : x.extractLsb' 63 1 = 0

theorem Root.boot {x : Addr} (h : control x) : Root x :=
  let f := h.fields
  ⟨h.1,f.p,f.rw,f.pwt,f.pcd,f.a,f.ps,f.restart,f.xd⟩

def page (l : Address_Translation) (x : Addr) : Translation :=
  { translated l (target x l.linear_address) with
    is_execute_disabled := Level_5_Or_4_Paging_PTE_Type.XD x == 1
    page_pat_pcd_pwt := Runtime.concatBits (leftSize := 2) (rightSize := 1)
      (Runtime.concatBits (leftSize := 1) (rightSize := 1)
        (Level_5_Or_4_Paging_PTE_Type.PAT x) (Level_5_Or_4_Paging_PTE_Type.PCD x))
      (Level_5_Or_4_Paging_PTE_Type.PWT x) }

structure Leaf [Bindings] (s : BusCpu) (l : Address_Translation) (access : Memory_Access_Type)
    (x : Addr) (out : Translation) : Prop where
  p : x.extractLsb' 0 1 = 1
  rw : x.extractLsb' 1 1 = 1
  a : x.extractLsb' 5 1 = 1
  fits : (fitsAction x).run s = (.ok true,s)
  execute : strictAnd (access == .Memory_Execute) (Level_5_Or_4_Paging_PTE_Type.XD x == 1) = false
  result : page l x = out
  permit :
    (do if (← Is_User_Mode_Access l) then
          pure (← Check_User_Mode_Access_Permission (page l x) l access)
        else pure (← Check_Supervisor_Mode_Access_Permission (page l x) l access) :
      Action Bool).run s = (.ok true,s)
  update : ∀ la pa pat level dirty,
    (Page_AD_Bit_Update la pa pat (x.extractLsb' 0 8) level dirty).run s = (.ok (),s)

theorem Leaf.cached [inst : Bindings] {s : BusCpu} {l : Address_Translation}
    (hc : Controls inst s) (hs : Supervisor l) (access : Memory_Access_Type) {x : Addr}
    (h : clean x) : Leaf s l access x (translated l (target x l.linear_address)) := by
  have f := h.fields
  have result : page l x = translated l (target x l.linear_address) := by
    simp only [page,Level_5_Or_4_Paging_PTE_Type.XD,f.xd,
      Level_5_Or_4_Paging_PTE_Type.PAT,f.ps,Level_5_Or_4_Paging_PTE_Type.PCD,f.pcd,
      Level_5_Or_4_Paging_PTE_Type.PWT,f.pwt]
    rfl
  refine ⟨f.p,f.rw,f.a,fits_run s hc.width h.1,?_,result,?_,?_⟩
  · simp only [Level_5_Or_4_Paging_PTE_Type.XD,f.xd,BitVec.reduceBEq,bool_no]
  · rw [result]
    exact authorization hc.cr0 hc.nxe hs access _
  · intro la pa pat level dirty
    rw [f.low]
    exact unchanged_ad s _ _ _ _ _

set_option maxHeartbeats 2200000 in
theorem four [inst : Bindings] {s : BusCpu} (hc : Controls inst s)
    {l : Address_Translation} (access : Memory_Access_Type) {out : Translation}
    {a b c d : Addr}
    (ha : WordAt s.external.ram (slot s.CR3 (index l.linear_address 39)) a) (fa : Root a)
    (hb : WordAt s.external.ram (slot a (index l.linear_address 30)) b) (cb : control b)
    (hc' : WordAt s.external.ram (slot b (index l.linear_address 21)) c) (cc : control c)
    (hd : WordAt s.external.ram (slot c (index l.linear_address 12)) d) (fd : Leaf s l access d out)
    (sa : (slot s.CR3 (index l.linear_address 39)).toNat + 8 ≤ statusPort.toNat)
    (sb : (slot a (index l.linear_address 30)).toNat + 8 ≤ statusPort.toNat)
    (sc : (slot b (index l.linear_address 21)).toNat + 8 ≤ statusPort.toNat)
    (sd : (slot c (index l.linear_address 12)).toNat + 8 ≤ statusPort.toNat)
    (restart : (X86.Runtime.guardedBool true (fun () => HLAT.Is_Address_Enabled
      l.linear_address)).run s = (.ok ⟨false,fun _ => rfl⟩,s))
    (pcd : X86.CR3.PCD.run s = (.ok (0#1),s))
    (pwt : X86.CR3.PWT.run s = (.ok (0#1),s)) :
    (Translate_With_4Level_Paging l access false).run s = (.ok out,s) := by
  rw [← fd.result]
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
  spec_bind_with restart
  spec_bind_with get_s
  spec_bind_with (show (pure (X86.Runtime.sliceInclusive s.CR3 51 12) :
    Action (BitVec 40)).run s = (.ok (s.CR3.extractLsb' 12 40),s) from rfl)
  spec_bind_with z12
  spec_bind_with z3
  spec_bind_with pcd
  spec_bind_with pwt
  refine (specM_bind_run _ _ (value := 0) (t := s) rfl).trans ?_
  spec_bind_with read0
  simp -zeta only [Level_5_Or_4_Paging_PML4E_Type.P,fa.p,Level_5_Or_4_Paging_PML4E_Type.RESERVED,
    fa.ps,BitVec.reduceBEq,Bool.false_eq_true,↓reduceIte]
  spec_bind_with (show (liftM (Std.Bits.Is_Zero (size := 1) 0) : Action Bool).run s =
    (.ok true,s) from rfl)
  spec_bind_with get_s
  spec_bind_with max
  spec_bind_with (fits_run s hc.width fa.below)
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
  simp only [Level_5_Or_4_Paging_PTE_Type.P,fd.p,BitVec.reduceBEq,Bool.false_eq_true,↓reduceIte]
  spec_bind_with get_s
  spec_bind_with max
  spec_bind_with fd.fits
  simp only [hc.nxe,BitVec.reduceBEq,Bool.not_true,bool_no,deny]
  spec_bind_with early
  simp only [Level_5_Or_4_Paging_PTE_Type.A,fd.a,Level_5_Or_4_Paging_PTE_Type.RW,fd.rw,
    BitVec.reduceBEq,
    bool_no,Bool.false_eq_true,↓reduceIte]
  spec_bind_with z12
  spec_bind_with get_s
  have or_false (x : Bool) : strictOr false x = x := by cases x <;> rfl
  simp only [hc.nxe,BitVec.reduceBEq,or_false,fd.execute,deny]
  spec_bind_with (protect s hc.cr4 l access _)
  spec_bind_with early
  spec_bind_with early
  spec_bind_with early
  by_cases wr : (access == .Memory_Write || access == .Memory_Read_Modify_Write) = true
  · rw [ite_eq_left wr]
    spec_bind_with cet_read
    spec_bind_with fd.permit
    simp only [bitSlice_get_bitVec,Int.reduceToNat]
    spec_bind_with (fd.update _ _ _ _ _)
    rfl
  · rw [ite_eq_right wr]
    spec_bind_with early
    rfl

end Kernel.Proofs.Direct.Walk.General
