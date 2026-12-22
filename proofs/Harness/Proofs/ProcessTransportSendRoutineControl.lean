import Harness.Proofs.ProcessTransportFormFlags
import Harness.Proofs.ServiceElfOpsSecure
import Harness.Proofs.ProcessSlotStackSpec
import Harness.Proofs.ProcessSlotCallSpec
import Harness.Proofs.ProcessSlotJumpSpec
import Harness.Proofs.ProcessSlotReadAluSpec

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.SendBlock
open _root_.Harness.Proofs.ProcessSlotTransport
open JobChannel.Startup
open X86 X86.Machine X86.Helpers X86Proofs
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

variable {r : KernelRun} {k t i : Nat}

private theorem saveRestore (p : Horizon r k t) (rule : StackStep) (raw : List UInt8)
    (pin : Slice image i raw)
    (op : ∀ s : Slot.CPU, (siteAccess i).Mapped s i raw.length → StackForm s raw)
    (size : siteLength i = raw.length := by rfl)
    (empty : liveOut i = 0 := by decide) : ExecutesSite r t i := by
  intro j s u bytes h
  have eq := h.bytes pin size
  subst bytes
  have out := rule (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u) (op s h.operand)
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.root h.before.mapped h.ready h.before.agree h.code h.step
  exact SiteOutput.ofAfter out ((FlagSet.empty _).project (by rw [empty]; decide))

theorem site1630 (p : Horizon r k t) (rule : StackStep) : ExecutesSite r t 0x1630 :=
  saveRestore (i := 0x1630) p rule [0x55] (Ops.pinned1630 (σ := Slot.Mem) (by decide)) fun s h =>
    .push 0x55 (by decide) (show OperandBytes s (pushAddr s) 8 from h).perms.2

theorem site1634 (p : Horizon r k t) (rule : StackStep) : ExecutesSite r t 0x1634 :=
  saveRestore (i := 0x1634) p rule [0x41, 0x56] (Ops.pinned1634 (σ := Slot.Mem) (by decide)) fun s h =>
    .pushRex 0x41 0x56 (by decide) (by decide) (show OperandBytes s (pushAddr s) 8 from h).perms.2

theorem site1636 (p : Horizon r k t) (rule : StackStep) : ExecutesSite r t 0x1636 :=
  saveRestore (i := 0x1636) p rule [0x53] (Ops.pinned1636 (σ := Slot.Mem) (by decide)) fun s h =>
    .push 0x53 (by decide) (show OperandBytes s (pushAddr s) 8 from h).perms.2

theorem site1680 (p : Horizon r k t) (rule : StackStep) : ExecutesSite r t 0x1680 :=
  saveRestore (i := 0x1680) p rule [0x5b] (Ops.pinned1680 (σ := Slot.Mem) (by decide)) fun s h =>
    .pop 0x5b (by decide) (show OperandBytes s (stackPtr s) 8 from h).perms.1

theorem site1681 (p : Horizon r k t) (rule : StackStep) : ExecutesSite r t 0x1681 :=
  saveRestore (i := 0x1681) p rule [0x41, 0x5e] (Ops.pinned1681 (σ := Slot.Mem) (by decide)) fun s h =>
    .popRex 0x41 0x5e (by decide) (by decide) (show OperandBytes s (stackPtr s) 8 from h).perms.1

theorem site1683 (p : Horizon r k t) (rule : StackStep) : ExecutesSite r t 0x1683 :=
  saveRestore (i := 0x1683) p rule [0x5d] (Ops.pinned1683 (σ := Slot.Mem) (by decide)) fun s h =>
    .pop 0x5d (by decide) (show OperandBytes s (stackPtr s) 8 from h).perms.1

private theorem invoke (p : Horizon r k t) (rule : CallRelStep) (disp : BitVec 32)
    (pin : Slice image i (encodeCallRel32 disp))
    (access : siteAccess i = .push := by rfl)
    (size : siteLength i = (encodeCallRel32 disp).length := by rfl)
    (target : (branchTarget (pcAt i) 5 (disp.signExtend 64)).toNat < Virtual.ceiling := by decide)
    (empty : liveOut i = 0 := by decide) : ExecutesSite r t i := by
  intro j s u bytes h
  have eq := h.bytes pin size
  subst bytes
  have operand := h.operand
  rw [access] at operand
  have room : OperandBytes s (pushAddr s) 8 := operand
  have out := rule (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u) disp
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.root h.before.mapped h.ready h.before.agree h.code
    (by rw [h.ip]; exact target) ⟨rfl, room.perms.2⟩ h.step
  exact SiteOutput.ofAfter out ((FlagSet.empty _).project (by rw [empty]; decide))

theorem site163d (p : Horizon r k t) (rule : CallRelStep) : ExecutesSite r t 0x163d :=
  invoke (i := 0x163d) p rule 0xffffeb22 (Ops.pinned163d (σ := Slot.Mem) (by decide))

theorem site1667 (p : Horizon r k t) (rule : CallRelStep) : ExecutesSite r t 0x1667 :=
  invoke (i := 0x1667) p rule 0xfffff5b6 (Ops.pinned1667 (σ := Slot.Mem) (by decide))

private theorem branch (p : Horizon r k t) (rule : JccRel8Step) (cc : BitVec 4) (disp : BitVec 8)
    (pin : Slice image i (jccOpcode8 cc :: immBytes 8 disp))
    (reads : KnownCondition (knownAt (pcAt i)) cc := by intro f; cases f <;> decide)
    (size : siteLength i = (jccOpcode8 cc :: immBytes 8 disp).length := by rfl)
    (target : (branchTarget (pcAt i) 2 (disp.signExtend 64)).toNat < Virtual.ceiling := by decide)
    (empty : liveOut i = 0 := by decide) : ExecutesSite r t i := by
  intro j s u bytes h
  have eq := h.bytes pin size
  subst bytes
  have flags : KnownCondition (knownAt s.RIP) cc := h.ip.symm ▸ reads
  have out := rule (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u) cc disp flags
    (fun _ => by rw [h.ip]; exact target)
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.mapped h.ready h.before.agree h.code h.step
  exact SiteOutput.ofAfter out ((FlagSet.empty _).project (by rw [empty]; decide))

theorem site164d (p : Horizon r k t) (rule : JccRel8Step) : ExecutesSite r t 0x164d :=
  branch (i := 0x164d) p rule 4 0x31 (Ops.pinned164d (σ := Slot.Mem) (by decide))

theorem site1656 (p : Horizon r k t) (rule : JccRel8Step) : ExecutesSite r t 0x1656 :=
  branch (i := 0x1656) p rule 3 0x28 (Ops.pinned1656 (σ := Slot.Mem) (by decide))

theorem site165f (p : Horizon r k t) (rule : JccRel8Step) : ExecutesSite r t 0x165f :=
  branch (i := 0x165f) p rule 3 0x1f (Ops.pinned165f (σ := Slot.Mem) (by decide))

theorem site164f (p : Horizon r k t) (rule : ReadAlu.CmpR64M64) : ExecutesSite r t 0x164f := by
  intro j s u bytes h
  have pin : Slice image 0x164f [0x48,0x3b,0x0d,0xc2,0xea,0x05,0x00] :=
    Ops.pinned164f (σ := Slot.Mem) (by decide)
  have eq := h.bytes pin
  subst bytes
  have operand : OperandBytes s ((AddrMode.rip 0x5eac2).addr s (pcAt 0x164f + 7)) 8 :=
    h.operand
  have out := rule (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    0x48 (by decide) 1 (.rip 0x5eac2) (by decide) (by decide) (by decide)
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.root h.before.mapped h.ready h.before.agree h.code
    ⟨rfl, by rw [h.ip]; exact operand.perms.1⟩ h.step
  exact SiteOutput.ofAfter out ((FlagSet.single (i := 0) rfl).project (by decide))

theorem site1658 (p : Horizon r k t) (rule : ReadAlu.CmpR64M64) : ExecutesSite r t 0x1658 := by
  intro j s u bytes h
  have pin : Slice image 0x1658 [0x48,0x3b,0x0d,0xc1,0xea,0x05,0x00] :=
    Ops.pinned1658 (σ := Slot.Mem) (by decide)
  have eq := h.bytes pin
  subst bytes
  have operand : OperandBytes s ((AddrMode.rip 0x5eac1).addr s (pcAt 0x1658 + 7)) 8 :=
    h.operand
  have out := rule (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    0x48 (by decide) 1 (.rip 0x5eac1) (by decide) (by decide) (by decide)
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.root h.before.mapped h.ready h.before.agree h.code
    ⟨rfl, by rw [h.ip]; exact operand.perms.1⟩ h.step
  exact SiteOutput.ofAfter out ((FlagSet.single (i := 0) rfl).project (by decide))

end JobChannel.HTTPS.Agent.ServiceElf.Transport.SendBlock
