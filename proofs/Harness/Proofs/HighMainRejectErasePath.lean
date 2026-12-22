import Harness.Proofs.HighMainRejectProtectedSpec

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.HighMain
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Http.Cpu
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

variable {s t u : Slot.CPU} {x : Word} {n : Nat}

section Scoped
variable [zone : SiteScope]

theorem EraseWalk.cert (h : EraseWalk x n s t) : CertWalk s t := by
  induction h with
  | nil => exact .nil _
  | cons step _ _ _ ih => exact .cons step ih

theorem EraseWalk.join (h : EraseWalk x n s t) (k : EraseWalk x n t u) :
    EraseWalk x n s u := by
  induction h with
  | nil => exact k
  | cons step effect target _ ih => exact .cons step effect target (ih k)

theorem EraseWalk.ordinary (h : ProtectedWalk s t) : EraseWalk x n s t := by
  induction h with
  | nil => exact .nil _
  | cons step keep target _ ih => exact .cons step (.inl keep) target ih

end Scoped

theorem AccessWipe.cert (h : AccessWipe s u) : CertWalk s u := by
  obtain ⟨_,_,_,a,b,_,_,_,c,d,_⟩ := h
  exact a.walk.join (.cons b (c.cert.join d.walk))

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighMain
