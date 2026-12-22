import Kernel.Proofs.VisitTxSendReturn
import Kernel.Proofs.UserCopyNetStamp
import Kernel.Proofs.UserCopyOtherReplay

namespace Kernel.Proofs.Direct.SlotModel
open X86.Machine X86Proofs Kernel.Spec
open Direct.NetRun.DenialVisit
open NetRow.VisitTx
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

theorem StackOnly.CopyRoute.Away.otherSite {pc : Addr} {op : Form}
    (site : StackOnly.CopyRoute.Away pc op) : CopyGuard.OtherSite pc op := by
  refine ⟨⟨⟨site.site,site.other.mx⟩,site.other.close⟩,site.other.copy,?_,?_,?_⟩ <;>
    intro eq <;> subst pc <;> exact site.other.extra rfl

namespace NetRow.VisitTx
variable {n : Nat} {x : View} {Q : View → Prop}

theorem stackLeafCopy (run : StackOnly.CopyRoute.Cert n x Q) :
    CopyGuard.PhysicalJournal.Cert n x Q := by
  induction run with
  | done out => exact .done out
  | step site pc guard allow _ ih =>
    exact .issue site.otherSite pc guard (fun s => stackJournal (allow s)) ih

theorem Budget.leafCopy (cert : StackOnly.CopyRoute.Cert n x Q) :
    CopyGuard.LeafCert Low n x Q := by
  induction cert with
  | done ok => exact .done ok
  | step site ip g safe _ ih =>
    exact .issue site.otherSite ip g (fun s => Budget.stackOnly (safe s)) ih

end NetRow.VisitTx
end Kernel.Proofs.Direct.SlotModel
