import Harness.Proofs.ProcessTransportFormFlags
import Harness.Proofs.ProcessSlotStackSpec
import Harness.Proofs.ProcessSlotRetSpec
import Harness.Proofs.ProcessSlotCallSpec
import Harness.Proofs.ProcessSlotJumpSpec
import Harness.Proofs.ProcessSlotCondSpec

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.EntropyPC
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView
open _root_.Harness.Proofs.ProcessSlotTransport
open JobChannel.Startup JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

variable {r : KernelRun} {k t i : Nat} {raw : List UInt8}

theorem pushSite (stack : StackStep) (p : Horizon r k t) (op : UInt8)
    (pin : Slice image i [op]) (opcode : PushOpcode op := by decide)
    (size : siteLength i = 1 := by rfl) (access : siteAccess i = .push := by rfl)
    (mask : Enough 0 (liveOut i) := by decide) : ExecutesSite r t i := by
  intro j s u bytes h
  have eq := h.bytes pin size
  subst bytes
  have operand := h.operand
  rw [access] at operand
  have mem : OperandBytes s (pushAddr s) 8 := operand
  have out := stack (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    (.push op opcode mem.perms.2)
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.root h.before.mapped h.ready h.before.agree h.code h.step
  exact SiteOutput.ofAfter out ((FlagSet.empty _).project mask)

theorem popSite (stack : StackStep) (p : Horizon r k t) (op : UInt8)
    (pin : Slice image i [op]) (opcode : PopOpcode op := by decide)
    (size : siteLength i = 1 := by rfl) (access : siteAccess i = .pop := by rfl)
    (mask : Enough 0 (liveOut i) := by decide) : ExecutesSite r t i := by
  intro j s u bytes h
  have eq := h.bytes pin size
  subst bytes
  have operand := h.operand
  rw [access] at operand
  have mem : OperandBytes s (stackPtr s) 8 := operand
  have out := stack (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    (.pop op opcode mem.perms.1)
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.root h.before.mapped h.ready h.before.agree h.code h.step
  exact SiteOutput.ofAfter out ((FlagSet.empty _).project mask)

theorem retSite (ret : RetStep) (p : Horizon r k t) (pin : Slice image i [0xc3])
    (size : siteLength i = 1 := by rfl) (access : siteAccess i = .ret := by rfl)
    (mask : Enough 0 (liveOut i) := by decide) : ExecutesSite r t i := by
  intro j s u bytes h
  have eq := h.bytes pin size
  subst bytes
  have operand := h.operand
  rw [access] at operand
  have mem : OperandBytes s (stackPtr s) 8 ∧ (stackTop s).toNat < memoryLimit Slot.Mem :=
    operand
  have out := ret (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.root h.before.mapped h.ready h.before.agree h.code
    ⟨⟨rfl,mem.1.perms.1⟩,mem.2⟩ h.step
  exact SiteOutput.ofAfter out ((FlagSet.empty _).project mask)

theorem callSite (call : CallRelStep) (p : Horizon r k t) (disp : BitVec 32)
    (pin : Slice image i (encodeCallRel32 disp))
    (target : (branchTarget (pcAt i) 5 (disp.signExtend 64)).toNat < Virtual.ceiling := by decide)
    (size : siteLength i = (encodeCallRel32 disp).length := by rfl)
    (access : siteAccess i = .push := by rfl)
    (mask : Enough 0 (liveOut i) := by decide) : ExecutesSite r t i := by
  intro j s u bytes h
  have eq := h.bytes pin size
  subst bytes
  have operand := h.operand
  rw [access] at operand
  have mem : OperandBytes s (pushAddr s) 8 := operand
  have out := call (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u) disp
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.root h.before.mapped h.ready h.before.agree h.code
    (by rw [h.ip]; exact target) ⟨rfl,mem.perms.2⟩ h.step
  exact SiteOutput.ofAfter out ((FlagSet.empty _).project mask)

theorem branchSite (jump : JccRel8Step) (p : Horizon r k t) (cc : BitVec 4) (disp : BitVec 8)
    (pin : Slice image i (jccOpcode8 cc :: immBytes 8 disp))
    (flags : KnownCondition (knownAt (pcAt i)) cc := by
      intro f hf
      cases f <;> revert hf <;> decide)
    (target : (branchTarget (pcAt i) 2 (disp.signExtend 64)).toNat < Virtual.ceiling := by decide)
    (size : siteLength i = (jccOpcode8 cc :: immBytes 8 disp).length := by rfl)
    (mask : Enough 0 (liveOut i) := by decide) : ExecutesSite r t i := by
  intro j s u bytes h
  have eq := h.bytes pin size
  subst bytes
  have reads : KnownCondition (knownAt s.RIP) cc := by rw [h.ip]; exact flags
  have out := jump (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    cc disp reads (fun _ => by rw [h.ip]; exact target)
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.mapped h.ready h.before.agree h.code h.step
  exact SiteOutput.ofAfter out ((FlagSet.empty _).project mask)

theorem condSite (cmov : CondStep) (p : Horizon r k t) (cc : BitVec 4)
    (pin : Slice image i raw) (form : CondCode cc raw)
    (flags : KnownCondition (knownAt (pcAt i)) cc := by
      intro f hf
      cases f <;> revert hf <;> decide)
    (size : siteLength i = raw.length := by rfl)
    (mask : Enough 0 (liveOut i) := by decide) : ExecutesSite r t i := by
  intro j s u bytes h
  have eq := h.bytes pin size
  subst bytes
  have reads : KnownCondition (knownAt s.RIP) cc := by rw [h.ip]; exact flags
  have out := cmov (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u) cc form reads
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.mapped h.ready h.before.agree h.code h.step
  exact SiteOutput.ofAfter out ((FlagSet.empty _).project mask)

end JobChannel.HTTPS.Agent.ServiceElf.Transport.EntropyPC
