import Kernel.Proofs.WalkPermission

namespace Kernel.Proofs.Direct.PrepRam
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Statement
open scoped X86.Machine.Hardware
open scoped X86.Runtime.Syntax
open Walk (Width width_cases Supervisor translated Path target bool_no)
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

abbrev Action := X86.Runtime.SpecM X86.Exception RamState

theorem no_ept (s : RamState) : Is_EPT_Enabled.run s = (.ok false,s) := by
  change (Except.ok (strictAnd (s.VMX_Operation_Mode == .VMX_Non_Root) false), s) = _
  cases s.VMX_Operation_Mode <;> rfl

theorem ptw [inst : Bindings] (s : RamState) (hs : Prelude.SMRRUnblocked inst s)
    (la pa : Addr) (pat : BitVec 3) (level : Paging_Level_Type) {x : Addr}
    (val : WordAt s.external pa x) :
    (Physical_Mem_Read_PTW la pa 64 pat level).run s = (.ok x,s) := by
  have hx : (Physical_Mem_Read_PTW.Binding.call la pa 64 pat level :
      X86.Runtime.SpecM X86.Exception RamState (BitVec 64)).run s = (.ok x,s) := by
    refine (specM_bind_run _ _ (no_ept s)).trans ?_
    have e := readBytes_run (exception := X86.Exception) 8
      (fun i => pa + BitVec.ofNat 64 i) (octet x) s hs val
    change (Bindings.PhysicalAccess.readBytes (exception := X86.Exception) 64
      (fun i => pa + BitVec.ofNat 64 i)).run s =
      (.ok (assembleBytes 64 8 (octet x)),s) at e
    rw [reconstruct] at e
    exact e
  unfold Physical_Mem_Read_PTW
  simp only [x86_runtime, show (0 : Int) ≤ 64 by decide, decide_true]
  simp only [bind,pure,ExceptT.bind,ExceptT.pure,ExceptT.run,ExceptT.mk,
    ExceptT.bindCont,StateT.bind,StateT.pure,tryCatch,tryCatchThe,
    MonadExceptOf.tryCatch,ExceptT.tryCatch]
  change Physical_Mem_Read_PTW.Binding.call la pa 64 pat level s = _ at hx
  rw [hx]
  rfl

section
variable [inst : Bindings]

theorem max_read (s : RamState) (hw : Width inst) :
    (liftM (Config.Read.Max_Physical_Address (exception := X86.Exception)) :
      Action Int).run s = (.ok inst.processor.config.Max_Physical_Address, s) := by
  show (Config.Read.Max_Physical_Address,s) = _
  unfold Config.Read.Max_Physical_Address
  rw [show Config.Value.Max_Physical_Address.value = inst.processor.config.Max_Physical_Address
    from rfl]
  unfold Width at hw
  generalize inst.processor.config.Max_Physical_Address = n at *
  have w : 46 ≤ n ∧ n ≤ 52 := hw
  rcases width_cases w with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem early_read (s : RamState) :
    (liftM (Config.Read.Feature_Early_Page_Access_Bit_Update (exception := X86.Exception)) :
      Action Bool).run s = (.ok inst.processor.config.Feature_Early_Page_Access_Bit_Update,s) := rfl

def fitsAction (x : Addr) : Action Bool := do
  let width ← Config.Read.Max_Physical_Address (exception := X86.Exception)
  return (← Std.Bits.Is_Zero (size := ((52 : Int) + (-width)))
    (← (do Runtime.assert (width ≤ 52)
           pure (BitVec.cast (by omega) (← require x[51:width]) :
             Runtime.Bits ((52 : Int) + (-width))))))

theorem fits_run (s : RamState) (hw : Width inst) {x : Addr} (h : x.toNat < 2^46) :
    (fitsAction x).run s = (.ok true,s) := by
  unfold fitsAction
  rw [specM_bind_run _ _ (max_read s hw)]
  have w : 46 ≤ inst.processor.config.Max_Physical_Address ∧
      inst.processor.config.Max_Physical_Address ≤ 52 := hw
  generalize inst.processor.config.Max_Physical_Address = n at w ⊢
  have hz (lo n : Nat) (hl : 46 ≤ lo) : x.extractLsb' lo n = 0 := by
    apply BitVec.eq_of_toNat_eq
    have b : x.toNat < 2^lo :=
      Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) hl)
    simp [BitVec.extractLsb',Nat.shiftRight_eq_div_pow,Nat.div_eq_of_lt b]
  rcases width_cases w with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine (specM_bind_run _ _ (t := s) (value := 0) ?_).trans ?_
    · change (Except.ok (x.extractLsb' 46 6),s) = _
      rw [hz 46 _ (by decide)]
    · rfl
  · refine (specM_bind_run _ _ (t := s) (value := 0) ?_).trans ?_
    · change (Except.ok (x.extractLsb' 47 5),s) = _
      rw [hz 47 _ (by decide)]
    · rfl
  · refine (specM_bind_run _ _ (t := s) (value := 0) ?_).trans ?_
    · change (Except.ok (x.extractLsb' 48 4),s) = _
      rw [hz 48 _ (by decide)]
    · rfl
  · refine (specM_bind_run _ _ (t := s) (value := 0) ?_).trans ?_
    · change (Except.ok (x.extractLsb' 49 3),s) = _
      rw [hz 49 _ (by decide)]
    · rfl
  · refine (specM_bind_run _ _ (t := s) (value := 0) ?_).trans ?_
    · change (Except.ok (x.extractLsb' 50 2),s) = _
      rw [hz 50 _ (by decide)]
    · rfl
  · refine (specM_bind_run _ _ (t := s) (value := 0) ?_).trans ?_
    · change (Except.ok (x.extractLsb' 51 1),s) = _
      rw [hz 51 _ (by decide)]
    · rfl
  · refine (specM_bind_run _ _ (t := s) (value := 0) ?_).trans ?_
    · change (Except.ok (x.extractLsb' 52 0),s) = _
      rw [hz 52 _ (by decide)]
    · rfl

omit inst in
theorem hlat_none (s : RamState) (v : Addr) :
    (HLAT.Is_Address_Enabled v).run s = (.ok false,s) := by
  have h : strictAnd (s.VMX_Operation_Mode == VMX_Operation_Type.VMX_Non_Root) false = false :=
    by cases s.VMX_Operation_Mode <;> rfl
  unfold HLAT.Is_Address_Enabled
  simp only [ExceptT.run, bind, ExceptT.bind, ExceptT.mk, StateT.bind, get, getThe,
    MonadStateOf.get, liftM, monadLift, MonadLift.monadLift, ExceptT.lift, Functor.map, StateT.map,
    StateT.get, pure, ExceptT.bindCont, VM_Exec_Controls3, liftNoSourceException_eq, ExceptT.adapt,
    VM_Exec_Controls3.Binding.call, ExceptT.pure, StateT.pure, BitVec.ofNat_eq_ofNat, Int.toNat_one,
    Except.mapError, HAnd.hAnd, AndOp.and, BitVec.reduceBEq, h, Bool.false_eq_true, ↓reduceIte]

omit inst in
theorem protect (s : RamState) (hcr : s.CR4 = 0x620#64) (linear : Address_Translation)
    (access : Memory_Access_Type) (key : BitVec 4) :
    (Check_Protection_Key_Access_Violation linear access key false).run s = (.ok (),s) := by
  have hpks : X86.CR4.PKS.run s = (.ok (0#1),s) := by
    change (Except.ok (BitVec.extractLsb' 24 1 s.CR4),s) = _
    rw [hcr]
    rfl
  unfold Check_Protection_Key_Access_Violation
  split
  · rfl
  · dsimp only
    refine (specM_bind_run _ _ hpks).trans ?_
    rfl

theorem unchanged_ad (s : RamState) (la pa : Addr) (pat : BitVec 3)
    (level : Paging_Level_Type) (dirty : Bool) :
    (Page_AD_Bit_Update la pa pat 0x63 level dirty).run s = (.ok (),s) := by
  cases dirty <;> rfl

end

structure Controls (b : Bindings) (s : RamState) : Prop where
  width : Width b
  smrr : Prelude.SMRRUnblocked b s
  cet : ∃ v, Prelude.ReportsCPUFeature b.processor s CPUID_CET_SS_Encoding v
  cr0 : s.CR0 = 0x80010033#64
  cr4 : s.CR4 = 0x620#64
  nxe : s.IA32_EFER.NXE = 1
  lme : s.IA32_EFER.LME = 1

theorem sup_access {s : RamState} {l : Address_Translation}
    (hc : s.CR0 = 0x80010033#64) (nx : s.IA32_EFER.NXE = 1)
    (hs : Supervisor l) (access : Memory_Access_Type) (p : Addr) :
    (Check_Supervisor_Mode_Access_Permission (translated l p) l access).run s = (.ok true,s) := by
  have wp : (X86.CR0.WP (exception := X86.Exception)).run s = (.ok (1#1),s) := by
    change (Except.ok (BitVec.extractLsb' 16 1 s.CR0),s) = _
    rw [hc]
    rfl
  unfold Check_Supervisor_Mode_Access_Permission
  rw [hs.shadow]
  cases access
  · rfl
  · spec_bind_with wp
    rfl
  · spec_bind_with wp
    rfl
  · spec_bind_with (show (get : Action RamState).run s = (.ok s,s) from rfl)
    rw [nx]
    rfl

theorem authorization {s : RamState} {l : Address_Translation}
    (hc : s.CR0 = 0x80010033#64) (nx : s.IA32_EFER.NXE = 1)
    (hs : Supervisor l) (access : Memory_Access_Type) (p : Addr) :
    (do if (← Is_User_Mode_Access l) then
          pure (← Check_User_Mode_Access_Permission (translated l p) l access)
        else pure (← Check_Supervisor_Mode_Access_Permission (translated l p) l access) :
      Action Bool).run s = (.ok true,s) := by
  rw [hs.priv]
  spec_bind_with (show (liftM (Except.ok false : Except (Runtime.Error Empty) Bool) : Action Bool).run s =
    (.ok false,s) from rfl)
  exact sup_access hc nx hs access p

theorem rights {s : RamState} {l : Address_Translation}
    (hc : s.CR0 = 0x80010033#64) (nx : s.IA32_EFER.NXE = 1)
    (hs : Supervisor l) (access : Memory_Access_Type) (p : Addr) :
    (Check_Access_Rights_Permission (translated l p) l access).run s = (.ok (),s) := by
  unfold Check_Access_Rights_Permission
  rw [hs.priv]
  spec_bind_with (show (liftM (Except.ok false : Except (Runtime.Error Empty) Bool) : Action Bool).run s =
    (.ok false,s) from rfl)
  spec_bind_with (sup_access hc nx hs access p)
  rfl

theorem root_pcd (s : RamState) (h : s.CR3.toNat % 4096 = 0) :
    X86.CR3.PCD.run s = (.ok (0#1),s) := by
  have lo : s.CR3.extractLsb' 0 12 = 0#12 := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.extractLsb',h]
  change (Except.ok (s.CR3.extractLsb' 4 1),s) = _
  rw [show s.CR3.extractLsb' 4 1 = 0#1 by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    omega]

theorem root_pwt (s : RamState) (h : s.CR3.toNat % 4096 = 0) :
    X86.CR3.PWT.run s = (.ok (0#1),s) := by
  have lo : s.CR3.extractLsb' 0 12 = 0#12 := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.extractLsb',h]
  change (Except.ok (s.CR3.extractLsb' 3 1),s) = _
  rw [show s.CR3.extractLsb' 3 1 = 0#1 by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    omega]

theorem no_restart (s : RamState) (v : Addr) :
    (X86.Runtime.guardedBool true (fun () => HLAT.Is_Address_Enabled v)).run s =
      (.ok ⟨false,fun _ => rfl⟩,s) := by
  unfold X86.Runtime.guardedBool
  simp only [dite_true]
  rw [specM_bind_run _ _ (hlat_none s v)]
  rfl

theorem read_four [inst : Bindings] {s : RamState} (hc : Controls inst s)
    {l : Address_Translation} (hs : Supervisor l) (access : Memory_Access_Type) {p : Addr}
    (path : Path s.external s.CR3 l.linear_address p) :
    (Translate_With_4Level_Paging l access false).run s = (.ok (translated l p),s) := by
  obtain ⟨root,a,b,c,d,ha,ca,hb,cb,hc',cc,hd,cd,rfl,_,_,_,_⟩ := path
  have fa := ca.fields
  have fb := cb.fields
  have fc := cc.fields
  have fd := cd.fields
  have read0 := ptw s hc.smrr l.linear_address _ 0 .PML4E ha
  have read1 := ptw s hc.smrr l.linear_address _ 0 .PDPTE hb
  have read2 := ptw s hc.smrr l.linear_address _ 0 .PDE hc'
  have read3 := ptw s hc.smrr l.linear_address _ 0 .PTE hd
  have max := max_read s hc.width
  have early := early_read (inst := inst) s
  obtain ⟨cet,hcet⟩ := hc.cet
  have cet_read := cpuidCETSS_run_any hcet
  have get_s : (get : Action RamState).run s = (.ok s,s) := rfl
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
    Level_5_Or_4_Paging_PDPTE_PD_Type.PS,fb.ps,BitVec.reduceBEq,
    bool_no,Bool.false_eq_true,↓reduceIte]
  spec_bind_with z12
  spec_bind_with z3
  spec_bind_with read2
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
    Level_5_Or_4_Paging_PDE_Type.PS,fc.ps,BitVec.reduceBEq,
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
    spec_bind_with (authorization hc.cr0 hc.nxe hs access (target d l.linear_address))
    simp only [bitSlice_get_bitVec,Int.reduceToNat,fd.low]
    spec_bind_with (unchanged_ad s _ _ _ _ _)
    rfl
  · rw [ite_eq_right wr]
    spec_bind_with early
    rfl

end Kernel.Proofs.Direct.PrepRam
