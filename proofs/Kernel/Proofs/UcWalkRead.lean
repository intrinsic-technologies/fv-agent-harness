import Kernel.Proofs.UcWalkFields
import Kernel.Proofs.Walk

namespace Kernel.Proofs.Direct.UcWalk
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Walk
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 350000

theorem leaf.general [inst : Bindings] {s : BusCpu} {l : Address_Translation}
    {x : Addr} (h : leaf x) (hc : Controls inst s) (hs : Supervisor l)
    (access : Memory_Access_Type) (kind : access = .Memory_Read ∨ access = .Memory_Write) :
    General.Leaf s l access x (raw l (target x l.linear_address)) := by
  have f := h.fields
  have result : General.page l x = raw l (target x l.linear_address) := by
    simp only [General.page,Level_5_Or_4_Paging_PTE_Type.XD,f.xd,
      Level_5_Or_4_Paging_PTE_Type.PAT,f.pat,Level_5_Or_4_Paging_PTE_Type.PCD,f.pcd,
      Level_5_Or_4_Paging_PTE_Type.PWT,f.pwt]
    rfl
  refine ⟨f.p,f.rw,f.a,h.fits s hc.width,?_,result,?_,?_⟩
  · rcases kind with rfl|rfl <;> rfl
  · rw [result]
    exact authorize hc.cr0 hs access kind _
  · intro la pa pat level dirty
    rw [f.low]
    exact ad_set s _ _ _ _ _

theorem four [inst : Bindings] {s : BusCpu} (hc : Controls inst s)
    {l : Address_Translation} (hs : Supervisor l) (access : Memory_Access_Type) {p : Addr}
    (kind : access = .Memory_Read ∨ access = .Memory_Write)
    (path : Path s.external.ram s.CR3 l.linear_address p) :
    (Translate_With_4Level_Paging l access false).run s = (.ok (raw l p),s) := by
  obtain ⟨root,a,b,c,d,ha,ca,hb,cb,hc',cc,hd,cd,rfl,sa,sb,sc,sd⟩ := path
  exact General.four (l := l) hc access ha (.boot ca) hb cb hc' cc hd
    (cd.general hc hs access kind) sa sb sc sd (no_restart s l.linear_address)
    (root_pcd s root) (root_pwt s root)

end Kernel.Proofs.Direct.UcWalk
