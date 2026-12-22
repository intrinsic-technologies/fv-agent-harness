import Harness.Proofs.ProcessTransportBioCallback

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.Bio
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open _root_.Harness.Spec.ServiceSecurity (ServiceDelta ServiceFlag)
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

variable {s t : Slot.CPU} {depth : Nat} {bs : Bytes}
  {env : Secure.Environment Slot.Mem} {value : Clock.Reading}

theorem Offered.scratchWrites (h : Offered s bs)
    (delta : Binary.Change s t ((stackPtr s).toNat-72) (stackPtr s).toNat) :
    SendWrites s t (stackPtr s).toNat 72 := by
  have high : 0x100060128 ≤ floor := by decide
  have room := stackBound h.frame
  exact .stack delta (by omega) (Nat.le_refl _) (Nat.le_refl _)

theorem Timeout.writes (h : Timeout env s t value) (entry : Offered s bs) :
    SendWrites s t (stackPtr s).toNat 72 :=
  entry.scratchWrites h.delta

theorem Stopped.writes (h : Stopped s t) (entry : Offered s bs) :
    SendWrites s t (stackPtr s).toNat 72 :=
  entry.scratchWrites h.delta

theorem callbackDelta (writes : SendWrites s t (stackPtr s).toNat depth)
    (space : Secure.globalEnd + depth ≤ (stackPtr s).toNat) :
    ServiceDelta s t (stackPtr s).toNat ∧
    ∀ x, ServiceFlag x → PhysicalMemory.read t.external x = PhysicalMemory.read s.external x := by
  change 0x103ef1000 + depth ≤ (stackPtr s).toNat at space
  refine ⟨⟨⟨fun u => writes.rights (ty := .Memory_Read) u,writes.other⟩,?_⟩,?_⟩
  · intro x protectedByte
    rcases protectedByte with app | policy | deadline | page
    · exact writes.gap x (by omega) (by omega)
    · exact writes.guard x (.inl policy)
    · exact writes.guard x (.inr deadline)
    · exact writes.gap x (by omega) (by omega)
  · intro x flag
    have bounds : 0x100060128 ≤ x.toNat ∧ x.toNat < 0x103ef1000 := by
      rcases flag with rfl | rfl | rfl <;> decide
    exact writes.gap x bounds.1 (by omega)

end JobChannel.HTTPS.Agent.ServiceElf.Transport.Bio
