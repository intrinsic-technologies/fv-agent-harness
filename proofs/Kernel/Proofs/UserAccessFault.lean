import Kernel.Proofs.UserAccessFaultCode
import Kernel.Proofs.SlotSupervisorBranch

namespace Kernel.Proofs.Direct.UserAccess

open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Walk
open scoped X86.Machine.Hardware X86.Runtime.Syntax
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 5000000
set_option pp.maxSteps 420

def TableRead (m : Ram) (root v : Addr) (shift : Nat) (x : Addr) : Prop :=
  WordAt m (slot root (index v shift)) x ∧
    (slot root (index v shift)).toNat + 8 ≤ statusPort.toNat

structure Absent (m : Ram) (root v : Addr) : Prop where
  aligned : root.toNat % 4096 = 0
  stop : ∃ a, TableRead m root v 39 a ∧ (a = 0 ∨ SlotSupervisor.parent a ∧
    ∃ b, TableRead m a v 30 b ∧ (b = 0 ∨ SlotSupervisor.parent b ∧
    ∃ c, TableRead m b v 21 c ∧ (c = 0 ∨ SlotSupervisor.parent c ∧
      TableRead m c v 12 0)))

theorem absentWalk [inst : Bindings] {s : BusCpu} (hc : Controls inst s)
    {l : Address_Translation} (hu : User l) (access : Memory_Access_Type)
    (path : Absent s.external.ram s.CR3 l.linear_address) :
    (Translate_With_4Level_Paging l access false).run s =
      (.error (pf l.linear_address access true),s) := by
  obtain ⟨root,a,⟨ha,sa⟩,more⟩ := path
  have read0 := ptw s hc.smrr l.linear_address _ 0 .PML4E sa ha
  have max := max_read s hc.width
  have early := early_read (inst := inst) s
  have get_s : (get : Action BusCpu).run s = (.ok s,s) := rfl
  have z12 : (Std.Bits.Zero 12 : Action (BitVec 12)).run s = (.ok 0,s) := rfl
  have z3 : (Std.Bits.Zero 3 : Action (BitVec 3)).run s = (.ok 0,s) := rfl
  have err := faultCode hc.cr4 hc.nxe hu access true
  have report : (liftM (Report_Page_Fault (code access true) l.linear_address) :
      Action Unit).run s = (.error (pf l.linear_address access true),s) := rfl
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
  rcases more with rfl | ⟨ca,b,⟨hb,sb⟩,more⟩
  · spec_bind_with err
    exact specM_bind_run_error _ _ report
  have fa := ca.fields
  have read1 := ptw s hc.smrr l.linear_address _ 0 .PDPTE sb hb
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
  rcases more with rfl | ⟨cb,c,⟨hc',sc⟩,more⟩
  · spec_bind_with err
    exact specM_bind_run_error _ _ report
  have fb := cb.fields
  have read2 := ptw s hc.smrr l.linear_address _ 0 .PDE sc hc'
  simp -zeta only [Level_5_Or_4_Paging_PDPTE_PD_Type.P,fb.p,BitVec.reduceBEq,Bool.false_eq_true,↓reduceIte]
  spec_bind_with get_s
  spec_bind_with max
  spec_bind_with (fits_run s hc.width cb.1)
  simp -zeta only [hc.nxe,Level_5_Or_4_Paging_PDPTE_PD_Type.XD,fb.xd,Level_5_Or_4_Paging_PDPTE_PD_Type.RESTART,fb.restart,
    BitVec.reduceBEq,Bool.not_true,bool_no,Bool.false_eq_true]
  spec_bind_with early
  simp -zeta only [Level_5_Or_4_Paging_PDPTE_PD_Type.A,fb.a,Level_5_Or_4_Paging_PDPTE_PD_Type.PCD,fb.pcd,
    Level_5_Or_4_Paging_PDPTE_PD_Type.PWT,fb.pwt,Level_5_Or_4_Paging_PDPTE_PD_Type.RW,fb.rw,
    Level_5_Or_4_Paging_PDPTE_PD_Type.PS,fb.ps,BitVec.reduceBEq,
    bool_no,Bool.false_eq_true,↓reduceIte]
  spec_bind_with z12
  spec_bind_with z3
  spec_bind_with read2
  rcases more with rfl | ⟨cc,hd,sd⟩
  · spec_bind_with err
    exact specM_bind_run_error _ _ report
  have fc := cc.fields
  have read3 := ptw s hc.smrr l.linear_address _ 0 .PTE sd hd
  simp only [Level_5_Or_4_Paging_PDE_Type.P,fc.p,BitVec.reduceBEq,Bool.false_eq_true,↓reduceIte]
  spec_bind_with get_s
  spec_bind_with max
  spec_bind_with (fits_run s hc.width cc.1)
  simp only [hc.nxe,Level_5_Or_4_Paging_PDE_Type.XD,fc.xd,Level_5_Or_4_Paging_PDE_Type.RESTART,fc.restart,
    BitVec.reduceBEq,Bool.not_true,bool_no,Bool.false_eq_true]
  spec_bind_with early
  simp only [Level_5_Or_4_Paging_PDE_Type.A,fc.a,Level_5_Or_4_Paging_PDE_Type.PCD,fc.pcd,
    Level_5_Or_4_Paging_PDE_Type.PWT,fc.pwt,Level_5_Or_4_Paging_PDE_Type.RW,fc.rw,
    Level_5_Or_4_Paging_PDE_Type.PS,fc.ps,BitVec.reduceBEq,
    bool_no,Bool.false_eq_true,↓reduceIte]
  spec_bind_with z12
  spec_bind_with z3
  spec_bind_with read3
  spec_bind_with err
  exact specM_bind_run_error _ _ report

end Kernel.Proofs.Direct.UserAccess
