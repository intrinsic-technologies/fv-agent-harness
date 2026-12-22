import Harness.Proofs.Transport.ReceiveRoutine
import Harness.Proofs.ProcessTransportFormFlags
import Harness.Proofs.ProcessSlotCallSpec
import Harness.Proofs.ProcessSlotMulFormReg

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.RecvBlock.Routine
open _root_.Harness.Proofs.ProcessSlotTransport
open JobChannel.Startup JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

variable {r : KernelRun} {k t i : Nat}

private theorem callSite (cut : Horizon r k t) (step : CallRelStep) (disp : BitVec 32)
    (pin : Slice image i (encodeCallRel32 disp))
    (target : (branchTarget (pcAt i) 5 (disp.signExtend 64)).toNat < Virtual.ceiling := by decide)
    (len : siteLength i = (encodeCallRel32 disp).length := by rfl)
    (access : siteAccess i = .push := by rfl)
    (flags : Enough 0 (liveOut i) := by decide) : ExecutesSite r t i := by
  intro j s u bytes h
  have eq := h.bytes pin len
  subst bytes
  have operand := h.operand
  rw [access] at operand
  have stack : OperandBytes s (pushAddr s) 8 := operand
  have out := step (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    disp (bootPin r) (cut.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.root h.before.mapped h.ready h.before.agree h.code
    (by rw [h.ip]; exact target) ⟨rfl,stack.perms.2⟩ h.step
  exact SiteOutput.ofAfter out ((FlagSet.empty _).project flags)

theorem at1692 (cut : Horizon r k t) (step : CallRelStep) : ExecutesSite r t 0x1692 :=
  callSite (i := 0x1692) cut step 0xffffeacd (Ops.pinned1692 (σ := Slot.Mem) (by decide))

theorem at16df (cut : Horizon r k t) (step : CallRelStep) : ExecutesSite r t 0x16df :=
  callSite (i := 0x16df) cut step 0xfffff6f8 (Ops.pinned16df (σ := Slot.Mem) (by decide))

theorem at16d2 (cut : Horizon r k t) (step : MulR64Step) : ExecutesSite r t 0x16d2 := by
  intro j s u bytes h
  have pin : Slice image 0x16d2 [0x48,0xf7,0xe2] :=
    Ops.pinned16d2 (σ := Slot.Mem) (by decide)
  have eq := h.bytes pin
  subst bytes
  have out := step (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    0x48 0xe2 (by decide) (by decide) (by decide) (bootPin r)
    (cut.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.mapped h.ready h.before.agree h.code h.step
  exact SiteOutput.ofAfter out ((FlagSet.empty _).project (by decide))

end JobChannel.HTTPS.Agent.ServiceElf.Transport.RecvBlock.Routine
