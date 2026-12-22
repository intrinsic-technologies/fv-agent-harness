import Harness.Proofs.ProcessTransportFormAckRead
import Harness.Proofs.ProcessTransportPushOps
import Harness.Proofs.ProcessSlotCallSpec
import Harness.Proofs.ProcessSlotRetSpec

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.PushSites
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView
open _root_.Harness.Proofs.ProcessSlotTransport
open JobChannel.Startup JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

variable {r : KernelRun} {k t i : Nat}

private theorem call (p : Horizon r k t) (run : CallRelStep) (disp : BitVec 32)
    (pin : Slice image i (encodeCallRel32 disp))
    (kind : siteAccess i = .push := by rfl)
    (target : (branchTarget (pcAt i) 5 (disp.signExtend 64)).toNat < Virtual.ceiling := by decide)
    (len : siteLength i = 5 := by rfl) (empty : liveOut i = 0 := by decide) :
    ExecutesSite r t i := by
  intro j s u bytes h
  have eq := h.bytes pin len
  subst bytes
  have operand := h.operand
  rw [kind] at operand
  have access : OperandBytes s (pushAddr s) 8 := operand
  have out := run (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    disp (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.root h.before.mapped h.ready h.before.agree h.code
    (by rw [h.ip]; exact target) ⟨rfl, access.perms.2⟩ h.step
  exact SiteOutput.ofAfter out (noLiveOut empty _)

theorem sited70 (p : Horizon r k t) (run : CallRelStep) : ExecutesSite r t 0xd70 :=
  call p run 0xfffff67f (Ops.pinnedd70 (σ := Slot.Mem) (by decide))

theorem sited89 (p : Horizon r k t) (run : CallRelStep) : ExecutesSite r t 0xd89 :=
  call p run 0xfffff3d6 (Ops.pinnedd89 (σ := Slot.Mem) (by decide))

theorem siteddb (p : Horizon r k t) (run : RetStep) : ExecutesSite r t 0xddb := by
  intro j s u bytes h
  have pin : Slice image 0xddb [0xc3] := Ops.pinnedddb (σ := Slot.Mem) (by decide)
  have eq := h.bytes pin
  subst bytes
  have operand : OperandBytes s (stackPtr s) 8 ∧ (stackTop s).toNat < memoryLimit Slot.Mem :=
    h.operand
  have out := run (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.root h.before.mapped h.ready h.before.agree h.code
    ⟨⟨rfl, operand.1.perms.1⟩, operand.2⟩ h.step
  exact SiteOutput.ofAfter out (noLiveOut (by decide) _)

end JobChannel.HTTPS.Agent.ServiceElf.Transport.PushSites
