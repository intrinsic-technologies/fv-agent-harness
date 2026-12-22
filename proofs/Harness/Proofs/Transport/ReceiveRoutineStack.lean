import Harness.Proofs.Transport.ReceiveRoutine
import Harness.Proofs.ProcessTransportCursorSiteResult
import Harness.Proofs.ProcessSlotStackSpec

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.RecvBlock.Routine
open _root_.Harness.Proofs.ProcessSlotTransport
open JobChannel.Startup JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

variable {r : KernelRun} {k t i : Nat}

private theorem stackSite (cut : Horizon r k t) (step : StackStep)
    (bs : List UInt8) (pin : Slice image i bs)
    (form : ∀ s : Slot.CPU, (siteAccess i).Mapped s i bs.length → StackForm s bs)
    (len : siteLength i = bs.length := by rfl)
    (flags : liveOut i = 0 := by decide) : ExecutesSite r t i := by
  intro j s u bytes h
  have eq := h.bytes pin len
  subst bytes
  have out := step (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    (form s h.operand) (bootPin r) (cut.cov.mono h.lt) h.before.user h.user h.event
    h.before.clear h.before.root h.before.mapped h.ready h.before.agree h.code h.step
  refine SiteOutput.ofAfter out ?_
  intro bit live
  rw [flags] at live
  change (0#64).getLsbD bit = true at live
  rw [BitVec.getLsbD_zero] at live
  contradiction

theorem at1685 (cut : Horizon r k t) (step : StackStep) : ExecutesSite r t 0x1685 :=
  stackSite (i := 0x1685) cut step [0x55] (Ops.pinned1685 (σ := Slot.Mem) (by decide)) fun s h =>
    .push 0x55 (by decide) (OperandBytes.perms (s := s) (ptr := pushAddr s) (n := 8) h).2

theorem at1689 (cut : Horizon r k t) (step : StackStep) : ExecutesSite r t 0x1689 :=
  stackSite (i := 0x1689) cut step [0x41,0x56] (Ops.pinned1689 (σ := Slot.Mem) (by decide)) fun s h =>
    .pushRex 0x41 0x56 (by decide) (by decide)
      (OperandBytes.perms (s := s) (ptr := pushAddr s) (n := 8) h).2

theorem at168b (cut : Horizon r k t) (step : StackStep) : ExecutesSite r t 0x168b :=
  stackSite (i := 0x168b) cut step [0x53] (Ops.pinned168b (σ := Slot.Mem) (by decide)) fun s h =>
    .push 0x53 (by decide) (OperandBytes.perms (s := s) (ptr := pushAddr s) (n := 8) h).2

theorem at16f8 (cut : Horizon r k t) (step : StackStep) : ExecutesSite r t 0x16f8 :=
  stackSite (i := 0x16f8) cut step [0x5b] (Ops.pinned16f8 (σ := Slot.Mem) (by decide)) fun s h =>
    .pop 0x5b (by decide) (OperandBytes.perms (s := s) (ptr := stackPtr s) (n := 8) h).1

theorem at16f9 (cut : Horizon r k t) (step : StackStep) : ExecutesSite r t 0x16f9 :=
  stackSite (i := 0x16f9) cut step [0x41,0x5e] (Ops.pinned16f9 (σ := Slot.Mem) (by decide)) fun s h =>
    .popRex 0x41 0x5e (by decide) (by decide)
      (OperandBytes.perms (s := s) (ptr := stackPtr s) (n := 8) h).1

theorem at16fb (cut : Horizon r k t) (step : StackStep) : ExecutesSite r t 0x16fb :=
  stackSite (i := 0x16fb) cut step [0x5d] (Ops.pinned16fb (σ := Slot.Mem) (by decide)) fun s h =>
    .pop 0x5d (by decide) (OperandBytes.perms (s := s) (ptr := stackPtr s) (n := 8) h).1

end JobChannel.HTTPS.Agent.ServiceElf.Transport.RecvBlock.Routine
