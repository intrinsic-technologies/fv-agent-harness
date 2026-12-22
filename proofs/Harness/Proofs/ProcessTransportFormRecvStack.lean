import Harness.Proofs.ProcessTransportCursorSiteResult
import Harness.Proofs.ProcessTransportRecvOps
import Harness.Proofs.ProcessTransportInitOps
import Harness.Proofs.ServiceElfOpsSecure
import Harness.Proofs.ProcessSlotStackSpec
import Harness.Proofs.ProcessSlotCallSpec

set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 2000000
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.RecvSite
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView
open _root_.Harness.Proofs.ProcessSlotTransport
open JobChannel.Startup JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

variable {r : KernelRun} {k t i : Nat}

private theorem stack (run : StackStep) (p : Horizon r k t) {bs : List UInt8}
    (pin : Slice image i bs) (make : ∀ s : Slot.CPU,
      (siteAccess i).Mapped s i bs.length → StackForm s bs)
    (size : siteLength i = bs.length := by rfl) (mask : liveOut i = 0 := by decide) :
    ExecutesSite r t i := by
  intro j s u bytes h
  have eq := h.bytes pin size
  subst bytes
  have out := run (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    (make s h.operand) (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event
    h.before.clear h.before.root h.before.mapped h.ready h.before.agree h.code h.step
  apply SiteOutput.ofAfter out
  intro bit live
  rw [mask] at live
  change (0#64).getLsbD bit = true at live
  rw [BitVec.getLsbD_zero] at live
  contradiction

private theorem call (run : CallRelStep) (p : Horizon r k t) (disp : BitVec 32)
    (pin : Slice image i (encodeCallRel32 disp))
    (size : siteLength i = (encodeCallRel32 disp).length := by rfl)
    (kind : siteAccess i = .push := by rfl)
    (limit : (branchTarget (pcAt i) 5 (disp.signExtend 64)).toNat < Virtual.ceiling := by decide)
    (mask : liveOut i = 0 := by decide) : ExecutesSite r t i := by
  intro j s u bytes h
  have eq := h.bytes pin size
  subst bytes
  have args := h.operand
  rw [kind] at args
  have data : OperandBytes s (pushAddr s) 8 := args
  have out := run (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    disp (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event
    h.before.clear h.before.root h.before.mapped h.ready h.before.agree h.code
    (by rw [h.ip]; exact limit) ⟨rfl,data.perms.2⟩ h.step
  apply SiteOutput.ofAfter out
  intro bit live
  rw [mask] at live
  change (0#64).getLsbD bit = true at live
  rw [BitVec.getLsbD_zero] at live
  contradiction

theorem atddc (run : StackStep) (p : Horizon r k t) : ExecutesSite r t 0xddc :=
  stack run p (i := 0xddc) (bs := [0x55]) (Ops.pinnedddc (σ := Slot.Mem) (by decide)) (fun s arg =>
    .push 0x55 (by decide) (show OperandBytes s (pushAddr s) 8 from arg).perms.2)

theorem atde0 (run : StackStep) (p : Horizon r k t) : ExecutesSite r t 0xde0 :=
  stack run p (i := 0xde0) (bs := [0x41, 0x57]) (Ops.pinnedde0 (σ := Slot.Mem) (by decide)) (fun s arg =>
    .pushRex 0x41 0x57 (by decide) (by decide) (show OperandBytes s (pushAddr s) 8 from arg).perms.2)

theorem atde2 (run : StackStep) (p : Horizon r k t) : ExecutesSite r t 0xde2 :=
  stack run p (i := 0xde2) (bs := [0x41, 0x56]) (Ops.pinnedde2 (σ := Slot.Mem) (by decide)) (fun s arg =>
    .pushRex 0x41 0x56 (by decide) (by decide) (show OperandBytes s (pushAddr s) 8 from arg).perms.2)

theorem atde4 (run : StackStep) (p : Horizon r k t) : ExecutesSite r t 0xde4 :=
  stack run p (i := 0xde4) (bs := [0x41, 0x54]) (Ops.pinnedde4 (σ := Slot.Mem) (by decide)) (fun s arg =>
    .pushRex 0x41 0x54 (by decide) (by decide) (show OperandBytes s (pushAddr s) 8 from arg).perms.2)

theorem atde6 (run : StackStep) (p : Horizon r k t) : ExecutesSite r t 0xde6 :=
  stack run p (i := 0xde6) (bs := [0x53]) (Ops.pinnedde6 (σ := Slot.Mem) (by decide)) (fun s arg =>
    .push 0x53 (by decide) (show OperandBytes s (pushAddr s) 8 from arg).perms.2)

theorem atdf0 (run : CallRelStep) (p : Horizon r k t) : ExecutesSite r t 0xdf0 :=
  call run p 0xfffff36f (Ops.pinneddf0 (σ := Slot.Mem) (by decide))

theorem ate2c (run : CallRelStep) (p : Horizon r k t) : ExecutesSite r t 0xe2c :=
  call run p 0xfffff92c (Ops.pinnede2c (σ := Slot.Mem) (by decide))

theorem ate39 (run : CallRelStep) (p : Horizon r k t) : ExecutesSite r t 0xe39 :=
  call run p 0xfffff326 (Ops.pinnede39 (σ := Slot.Mem) (by decide))

theorem ated1 (run : CallRelStep) (p : Horizon r k t) : ExecutesSite r t 0xed1 :=
  call run p 0xfffff51e (Ops.pinneded1 (σ := Slot.Mem) (by decide))

theorem atedd (run : StackStep) (p : Horizon r k t) : ExecutesSite r t 0xedd :=
  stack run p (i := 0xedd) (bs := [0x5B]) (Ops.pinnededd (σ := Slot.Mem) (by decide)) (fun s arg =>
    .pop 0x5B (by decide) (show OperandBytes s (stackPtr s) 8 from arg).perms.1)

theorem atede (run : StackStep) (p : Horizon r k t) : ExecutesSite r t 0xede :=
  stack run p (i := 0xede) (bs := [0x41, 0x5C]) (Ops.pinnedede (σ := Slot.Mem) (by decide)) (fun s arg =>
    .popRex 0x41 0x5C (by decide) (by decide) (show OperandBytes s (stackPtr s) 8 from arg).perms.1)

theorem atee0 (run : StackStep) (p : Horizon r k t) : ExecutesSite r t 0xee0 :=
  stack run p (i := 0xee0) (bs := [0x41, 0x5E]) (Ops.pinnedee0 (σ := Slot.Mem) (by decide)) (fun s arg =>
    .popRex 0x41 0x5E (by decide) (by decide) (show OperandBytes s (stackPtr s) 8 from arg).perms.1)

theorem atee2 (run : StackStep) (p : Horizon r k t) : ExecutesSite r t 0xee2 :=
  stack run p (i := 0xee2) (bs := [0x41, 0x5F]) (Ops.pinnedee2 (σ := Slot.Mem) (by decide)) (fun s arg =>
    .popRex 0x41 0x5F (by decide) (by decide) (show OperandBytes s (stackPtr s) 8 from arg).perms.1)

theorem atee4 (run : StackStep) (p : Horizon r k t) : ExecutesSite r t 0xee4 :=
  stack run p (i := 0xee4) (bs := [0x5D]) (Ops.pinnedee4 (σ := Slot.Mem) (by decide)) (fun s arg =>
    .pop 0x5D (by decide) (show OperandBytes s (stackPtr s) 8 from arg).perms.1)

theorem at1ebaa (run : StackStep) (p : Horizon r k t) : ExecutesSite r t 0x1ebaa :=
  stack run p (i := 0x1ebaa) (bs := [0x55]) (Ops.pinned1ebaa (σ := Slot.Mem) (by decide)) (fun s arg =>
    .push 0x55 (by decide) (show OperandBytes s (pushAddr s) 8 from arg).perms.2)

theorem at1ebb5 (run : StackStep) (p : Horizon r k t) : ExecutesSite r t 0x1ebb5 :=
  stack run p (i := 0x1ebb5) (bs := [0x5D]) (Ops.pinned1ebb5 (σ := Slot.Mem) (by decide)) (fun s arg =>
    .pop 0x5D (by decide) (show OperandBytes s (stackPtr s) 8 from arg).perms.1)

theorem at1f26f (run : StackStep) (p : Horizon r k t) : ExecutesSite r t 0x1f26f :=
  stack run p (i := 0x1f26f) (bs := [0x55]) (Ops.pinned1f26f (σ := Slot.Mem) (by decide)) (fun s arg =>
    .push 0x55 (by decide) (show OperandBytes s (pushAddr s) 8 from arg).perms.2)

theorem at1f27a (run : StackStep) (p : Horizon r k t) : ExecutesSite r t 0x1f27a :=
  stack run p (i := 0x1f27a) (bs := [0x5D]) (Ops.pinned1f27a (σ := Slot.Mem) (by decide)) (fun s arg =>
    .pop 0x5D (by decide) (show OperandBytes s (stackPtr s) 8 from arg).perms.1)

theorem at260f5 (run : StackStep) (p : Horizon r k t) : ExecutesSite r t 0x260f5 :=
  stack run p (i := 0x260f5) (bs := [0x55]) (Ops.pinned260f5 (σ := Slot.Mem) (by decide)) (fun s arg =>
    .push 0x55 (by decide) (show OperandBytes s (pushAddr s) 8 from arg).perms.2)

theorem at26100 (run : StackStep) (p : Horizon r k t) : ExecutesSite r t 0x26100 :=
  stack run p (i := 0x26100) (bs := [0x5D]) (Ops.pinned26100 (σ := Slot.Mem) (by decide)) (fun s arg =>
    .pop 0x5D (by decide) (show OperandBytes s (stackPtr s) 8 from arg).perms.1)

theorem at13db (run : CallRelStep) (p : Horizon r k t) : ExecutesSite r t 0x13db :=
  call run p 0x1d7ca (Ops.pinned13db (σ := Slot.Mem) (by decide))

theorem at13e7 (run : CallRelStep) (p : Horizon r k t) : ExecutesSite r t 0x13e7 :=
  call run p 0x1de83 (Ops.pinned13e7 (σ := Slot.Mem) (by decide))

theorem at13f3 (run : CallRelStep) (p : Horizon r k t) : ExecutesSite r t 0x13f3 :=
  call run p 0x24cfd (Ops.pinned13f3 (σ := Slot.Mem) (by decide))

end JobChannel.HTTPS.Agent.ServiceElf.Transport.RecvSite
