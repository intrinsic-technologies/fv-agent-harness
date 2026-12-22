import Harness.Proofs.ProcessTransportPollSitesMove
import Harness.Proofs.ServiceElfOpsSecure
import Harness.Proofs.ProcessSlotRetSpec

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.PollSites
open _root_.Harness.Proofs.ProcessSlotTransport
open JobChannel.Startup JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3
variable {r : KernelRun} {k t i : Nat} {bs : List UInt8}

theorem nearReturn (step : RetStep) (p : Horizon r k t)
    (pin : Slice image i [0xc3]) (size : siteLength i = 1)
    (access : siteAccess i = .ret) (empty : liveOut i = 0) :
    ExecutesSite r t i := by
  apply pinned pin size
  intro j s u h
  have operand := h.operand
  rw [access] at operand
  have ret : OperandBytes s (stackPtr s) 8 ∧ (stackTop s).toNat < memoryLimit Slot.Mem :=
    operand
  have out := step (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.root h.before.mapped h.ready h.before.agree h.code
    ⟨⟨rfl,ret.1.perms.1⟩,ret.2⟩ h.step
  exact SiteOutput.ofAfter out (discarded empty _)

theorem atb2e (step : RetStep) (p : Horizon r k t) : ExecutesSite r t 0xb2e :=
  nearReturn step p (Ops.pinnedb2e (σ := Slot.Mem) (by decide)) rfl rfl (by decide)

theorem at12aa (step : StackStep) (p : Horizon r k t) : ExecutesSite r t 0x12aa :=
  stack (i := 0x12aa) (bs := [0x55]) step p
    (Ops.pinned12aa (σ := Slot.Mem) (by decide)) rfl .push rfl
    (fun s h => .push 0x55 (by decide)
      (show OperandBytes s (pushAddr s) 8 from h).perms.2) (by decide)

theorem at12ab (p : Horizon r k t) : ExecutesSite r t 0x12ab :=
  register p 0x48 0xe5 (by decide) (by decide)
    (Ops.pinned12ab (σ := Slot.Mem) (by decide)) rfl (by decide)

theorem at12ae (step : CallRelStep) (p : Horizon r k t) : ExecutesSite r t 0x12ae :=
  call step p 0xffffeeb1 (Ops.pinned12ae (σ := Slot.Mem) (by decide))
    rfl rfl (by decide) (by decide)

theorem at12d4 (step : StackStep) (p : Horizon r k t) : ExecutesSite r t 0x12d4 :=
  stack (i := 0x12d4) (bs := [0x5d]) step p
    (Ops.pinned12d4 (σ := Slot.Mem) (by decide)) rfl .pop rfl
    (fun s h => .pop 0x5d (by decide)
      (show OperandBytes s (stackPtr s) 8 from h).perms.1) (by decide)

theorem at12d5 (step : RetStep) (p : Horizon r k t) : ExecutesSite r t 0x12d5 :=
  nearReturn step p (Ops.pinned12d5 (σ := Slot.Mem) (by decide)) rfl rfl (by decide)

end JobChannel.HTTPS.Agent.ServiceElf.Transport.PollSites
