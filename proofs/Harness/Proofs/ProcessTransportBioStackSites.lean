import Harness.Proofs.ProcessSlotRetSpec
import Harness.Proofs.ProcessTransportCursorSiteResult
import Harness.Proofs.ProcessTransportBioOps
import Harness.Proofs.ProcessSlotStackSpec
import Harness.Proofs.ProcessSlotCallSpec

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.Bio
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView
open _root_.Harness.Proofs.ProcessSlotTransport
open JobChannel.Startup JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

variable {r : KernelRun} {k t i : Nat}

private theorem stackSite (p : Horizon r k t) (step : StackStep) {raw : List UInt8}
    (pin : Slice image i raw) (size : siteLength i = raw.length) (empty : liveOut i = 0)
    (form : ∀ {s : Slot.CPU}, (siteAccess i).Mapped s i raw.length → StackForm s raw) :
    ExecutesSite r t i := by
  intro j s u bytes h
  have eq := h.bytes pin size
  subst bytes
  have out := step (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    (form h.operand) (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event
    h.before.clear h.before.root h.before.mapped h.ready h.before.agree h.code h.step
  refine SiteOutput.ofAfter out ?_
  intro bit live
  rw [empty] at live
  change (0#64).getLsbD bit = true at live
  rw [BitVec.getLsbD_zero] at live
  contradiction

private theorem callSite (p : Horizon r k t) (step : CallRelStep) (disp : BitVec 32)
    (pin : Slice image i (encodeCallRel32 disp)) (size : siteLength i = (encodeCallRel32 disp).length)
    (empty : liveOut i = 0) (push : siteAccess i = .push)
    (limit : (branchTarget (pcAt i) 5 (disp.signExtend 64)).toNat < Virtual.ceiling) :
    ExecutesSite r t i := by
  intro j s u bytes h
  have eq := h.bytes pin size
  subst bytes
  have operand := h.operand
  rw [push] at operand
  have room : OperandBytes s (pushAddr s) 8 := operand
  have out := step (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    disp (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event
    h.before.clear h.before.root h.before.mapped h.ready h.before.agree h.code
    (by rw [h.ip]; exact limit) ⟨rfl,room.perms.2⟩ h.step
  refine SiteOutput.ofAfter out ?_
  intro bit live
  rw [empty] at live
  change (0#64).getLsbD bit = true at live
  rw [BitVec.getLsbD_zero] at live
  contradiction

theorem sitec3b (p : Horizon r k t) (step : StackStep) : ExecutesSite r t 0xc3b := by
  apply stackSite p step (raw := [0x55]) (Ops.pinnedc3b (σ := Slot.Mem) (by decide)) rfl (by decide)
  intro s operand
  have room : OperandBytes s (pushAddr s) 8 := operand
  exact .push 0x55 (by decide) room.perms.2

theorem sitec3f (p : Horizon r k t) (step : StackStep) : ExecutesSite r t 0xc3f := by
  apply stackSite p step (raw := [0x41, 0x57]) (Ops.pinnedc3f (σ := Slot.Mem) (by decide)) rfl (by decide)
  intro s operand
  have room : OperandBytes s (pushAddr s) 8 := operand
  exact .pushRex 0x41 0x57 (by decide) (by decide) room.perms.2

theorem sitec41 (p : Horizon r k t) (step : StackStep) : ExecutesSite r t 0xc41 := by
  apply stackSite p step (raw := [0x41, 0x56]) (Ops.pinnedc41 (σ := Slot.Mem) (by decide)) rfl (by decide)
  intro s operand
  have room : OperandBytes s (pushAddr s) 8 := operand
  exact .pushRex 0x41 0x56 (by decide) (by decide) room.perms.2

theorem sitec43 (p : Horizon r k t) (step : StackStep) : ExecutesSite r t 0xc43 := by
  apply stackSite p step (raw := [0x41, 0x55]) (Ops.pinnedc43 (σ := Slot.Mem) (by decide)) rfl (by decide)
  intro s operand
  have room : OperandBytes s (pushAddr s) 8 := operand
  exact .pushRex 0x41 0x55 (by decide) (by decide) room.perms.2

theorem sitec45 (p : Horizon r k t) (step : StackStep) : ExecutesSite r t 0xc45 := by
  apply stackSite p step (raw := [0x41, 0x54]) (Ops.pinnedc45 (σ := Slot.Mem) (by decide)) rfl (by decide)
  intro s operand
  have room : OperandBytes s (pushAddr s) 8 := operand
  exact .pushRex 0x41 0x54 (by decide) (by decide) room.perms.2

theorem sitec47 (p : Horizon r k t) (step : StackStep) : ExecutesSite r t 0xc47 := by
  apply stackSite p step (raw := [0x53]) (Ops.pinnedc47 (σ := Slot.Mem) (by decide)) rfl (by decide)
  intro s operand
  have room : OperandBytes s (pushAddr s) 8 := operand
  exact .push 0x53 (by decide) room.perms.2

theorem sitec48 (p : Horizon r k t) (step : StackStep) : ExecutesSite r t 0xc48 := by
  apply stackSite p step (raw := [0x50]) (Ops.pinnedc48 (σ := Slot.Mem) (by decide)) rfl (by decide)
  intro s operand
  have room : OperandBytes s (pushAddr s) 8 := operand
  exact .push 0x50 (by decide) room.perms.2

theorem sitec8e (p : Horizon r k t) (step : CallRelStep) : ExecutesSite r t 0xc8e :=
  callSite p step 0xfffff38c (Ops.pinnedc8e (σ := Slot.Mem) (by decide)) rfl (by decide) rfl (by decide)

theorem sitec9a (p : Horizon r k t) (step : CallRelStep) : ExecutesSite r t 0xc9a :=
  callSite p step 0x4c (Ops.pinnedc9a (σ := Slot.Mem) (by decide)) rfl (by decide) rfl (by decide)

theorem sitecb6 (p : Horizon r k t) (step : CallRelStep) : ExecutesSite r t 0xcb6 :=
  callSite p step 0xfffffaa2 (Ops.pinnedcb6 (σ := Slot.Mem) (by decide)) rfl (by decide) rfl (by decide)

theorem sitece0 (p : Horizon r k t) (step : StackStep) : ExecutesSite r t 0xce0 := by
  apply stackSite p step (raw := [0x5B]) (Ops.pinnedce0 (σ := Slot.Mem) (by decide)) rfl (by decide)
  intro s operand
  have room : OperandBytes s (stackPtr s) 8 := operand
  exact .pop 0x5b (by decide) room.perms.1

theorem sitece1 (p : Horizon r k t) (step : StackStep) : ExecutesSite r t 0xce1 := by
  apply stackSite p step (raw := [0x41, 0x5C]) (Ops.pinnedce1 (σ := Slot.Mem) (by decide)) rfl (by decide)
  intro s operand
  have room : OperandBytes s (stackPtr s) 8 := operand
  exact .popRex 0x41 0x5c (by decide) (by decide) room.perms.1

theorem sitece3 (p : Horizon r k t) (step : StackStep) : ExecutesSite r t 0xce3 := by
  apply stackSite p step (raw := [0x41, 0x5D]) (Ops.pinnedce3 (σ := Slot.Mem) (by decide)) rfl (by decide)
  intro s operand
  have room : OperandBytes s (stackPtr s) 8 := operand
  exact .popRex 0x41 0x5d (by decide) (by decide) room.perms.1

theorem sitece5 (p : Horizon r k t) (step : StackStep) : ExecutesSite r t 0xce5 := by
  apply stackSite p step (raw := [0x41, 0x5E]) (Ops.pinnedce5 (σ := Slot.Mem) (by decide)) rfl (by decide)
  intro s operand
  have room : OperandBytes s (stackPtr s) 8 := operand
  exact .popRex 0x41 0x5e (by decide) (by decide) room.perms.1

theorem sitece7 (p : Horizon r k t) (step : StackStep) : ExecutesSite r t 0xce7 := by
  apply stackSite p step (raw := [0x41, 0x5F]) (Ops.pinnedce7 (σ := Slot.Mem) (by decide)) rfl (by decide)
  intro s operand
  have room : OperandBytes s (stackPtr s) 8 := operand
  exact .popRex 0x41 0x5f (by decide) (by decide) room.perms.1

theorem sitece9 (p : Horizon r k t) (step : StackStep) : ExecutesSite r t 0xce9 := by
  apply stackSite p step (raw := [0x5D]) (Ops.pinnedce9 (σ := Slot.Mem) (by decide)) rfl (by decide)
  intro s operand
  have room : OperandBytes s (stackPtr s) 8 := operand
  exact .pop 0x5d (by decide) room.perms.1

theorem sitecea (p : Horizon r k t) (step : RetStep) : ExecutesSite r t 0xcea := by
  intro j s u bytes h
  have eq : bytes = [0xc3] := h.bytes (Ops.pinnedcea (σ := Slot.Mem) (by decide))
  subst bytes
  have room : OperandBytes s (stackPtr s) 8 ∧ (stackTop s).toNat < memoryLimit Slot.Mem :=
    h.operand
  have out := step (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event
    h.before.clear h.before.root h.before.mapped h.ready h.before.agree h.code
    ⟨⟨rfl,room.1.perms.1⟩,room.2⟩ h.step
  refine SiteOutput.ofAfter out ?_
  intro bit live
  change (0#64).getLsbD bit = true at live
  rw [BitVec.getLsbD_zero] at live
  contradiction

end JobChannel.HTTPS.Agent.ServiceElf.Transport.Bio
