import Harness.Proofs.ServiceElfClockAsk
import Harness.Proofs.ProcessAppSendPath
import Harness.Proofs.ProcessTransportAppReadRoute

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.AppRead
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer X86Proofs
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

variable {s t u : Slot.CPU} {i j n : Nat} {vs : List Word} {v : Word}

inductive Segment : Slot.CPU → Slot.CPU → Prop
  | still {s u : Slot.CPU} (clean : AppSend.CleanWalk s u) (path : AppSend.Unchanged s u) : Segment s u
  | stack {s u : Slot.CPU} (edge : ServiceStep s u) (clean : AppSend.QuietSite u.RIP)
      (target : AppSend.OrdinaryTarget u.RIP)
      (change : Binary.Change s u ((stackPtr s).toNat - 8) (stackPtr s).toNat)
      (room : Launch.Machine.srcEnd + 8 ≤ (stackPtr s).toNat) : Segment s u
  | join {s t u : Slot.CPU} (left : Segment s t) (right : Segment t u) : Segment s u

theorem Segment.clean (h : Segment s u) : AppSend.CleanWalk s u := by
  induction h with
  | still path _ => exact path
  | stack edge ok _ _ _ => exact .one edge ok
  | join _ _ a b => exact a.join b

theorem Segment.ofPath (p : AppSend.Path s u i) : Segment s u :=
  .still p.clean p.unchanged

theorem Segment.push (p : Secure.Point s i (n+1) vs) (call : Pushed s u j v)
    (edge : ServiceStep s u) (ok : AppSend.QuietSite (pcAt j) := by decide)
    (dst : AppSend.OrdinaryTarget (pcAt j) := by decide) : Segment s u := by
  have high : Launch.Machine.srcEnd + 8 * (n+1) ≤ (stackPtr s).toNat := p.high
  exact .stack edge (by rw [call.rip]; exact ok) (by rw [call.rip]; exact dst)
    (Clock.pushedFrame p.toFrame call).2.2 (by omega)

end JobChannel.HTTPS.Agent.ServiceElf.Transport.AppRead
