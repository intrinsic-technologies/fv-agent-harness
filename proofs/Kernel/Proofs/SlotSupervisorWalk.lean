import Kernel.Proofs.SlotSupervisorBranch
import Kernel.Proofs.WalkGeneral

namespace Kernel.Proofs.Direct.SlotSupervisor

open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Walk
open scoped X86.Runtime.Syntax
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 350000

theorem parent.general {x : Addr} (h : parent x) : General.Root x :=
  let f := h.fields
  ⟨h.1,f.p,f.rw,f.pwt,f.pcd,f.a,f.ps,f.restart,f.xd⟩

theorem four [inst : Bindings] {s : BusCpu} (hc : Controls inst s)
    {l : Address_Translation} (hs : Supervisor l) (access : Memory_Access_Type) {p : Addr}
    (path : Path s.external.ram s.CR3 l.linear_address p)
    (restart : (X86.Runtime.guardedBool true (fun () => HLAT.Is_Address_Enabled
      l.linear_address)).run s = (.ok ⟨false,fun _ => rfl⟩,s))
    (pcd : X86.CR3.PCD.run s = (.ok (0#1),s))
    (pwt : X86.CR3.PWT.run s = (.ok (0#1),s)) :
    (Translate_With_4Level_Paging l access false).run s = (.ok (translated l p),s) := by
  obtain ⟨_,a,b,c,d,ha,ca,hb,cb,hc',cc,hd,cd,rfl,sa,sb,sc,sd⟩ := path
  exact General.four (l := l) hc access ha ca.general hb cb hc' cc hd
    (.cached hc hs access cd) sa sb sc sd restart pcd pwt

end Kernel.Proofs.Direct.SlotSupervisor
