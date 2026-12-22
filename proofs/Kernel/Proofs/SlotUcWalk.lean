import Kernel.Proofs.SlotUcPath
import Kernel.Proofs.SlotSupervisorWalk
import Kernel.Proofs.UcWalkRead

namespace Kernel.Proofs.Direct.SlotUc

open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Walk
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 350000

theorem four [inst : Bindings] {s : BusCpu} (hc : Controls inst s)
    {l : Address_Translation} (hs : Supervisor l) (access : Memory_Access_Type) {p : Addr}
    (kind : access = .Memory_Read ∨ access = .Memory_Write)
    (path : Path s.external.ram s.CR3 l.linear_address p) :
    (Translate_With_4Level_Paging l access false).run s = (.ok (UcWalk.raw l p),s) := by
  obtain ⟨root,a,b,c,d,ha,ca,hb,cb,hc',cc,hd,cd,rfl,sa,sb,sc,sd⟩ := path
  exact General.four (l := l) hc access ha ca.general hb cb hc' cc hd
    (cd.general hc hs access kind) sa sb sc sd (no_restart s l.linear_address)
    (root_pcd s root) (root_pwt s root)

end Kernel.Proofs.Direct.SlotUc
