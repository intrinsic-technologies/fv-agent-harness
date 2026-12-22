import Harness.Proofs.HelperSites
import Harness.Proofs.ProcessTransportFormFlags
import Harness.Proofs.ProcessTransportCallOps
import Harness.Proofs.ProcessTransportPollOps
import Harness.Proofs.ServiceElfOpsUlib
import Harness.Proofs.ProcessSlotForms
import Harness.Proofs.ProcessSlotStackSpec
import Harness.Proofs.ProcessSlotCallSpec

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.HelperSites
open _root_.Harness.Proofs.ProcessSlotTransport
open JobChannel.Startup JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

variable {r : KernelRun} {k t : Nat}

theorem move (p : Horizon r k t) (i : Nat) (m : UInt8)
    (pin : Slice image i [0x48,0x89,m])
    (reg : modrmMod m = 3 := by decide)
    (size : siteLength i = 3 := by rfl)
    (dead : Enough 0 (liveOut i) := by decide) : ExecutesSite r t i := by
  intro j s u bytes h
  have eq := h.bytes pin size
  subst bytes
  have out := movRRStep (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    0x48 m (by decide) reg (bootPin r)
    (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.mapped h.ready h.before.agree h.code h.step
  exact SiteOutput.ofAfter out ((FlagSet.empty _).project dead)

theorem save (p : Horizon r k t) (stack : StackStep) (i : Nat)
    (pin : Slice image i [0x55])
    (size : siteLength i = 1 := by rfl)
    (access : siteAccess i = .push := by rfl)
    (dead : Enough 0 (liveOut i) := by decide) : ExecutesSite r t i := by
  intro j s u bytes h
  have eq := h.bytes pin size
  subst bytes
  have operand : OperandBytes s (pushAddr s) 8 := by
    have ok := h.operand
    rw [access] at ok
    exact ok
  have out := stack (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    (.push 0x55 (by decide) operand.perms.2) (bootPin r)
    (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.root h.before.mapped h.ready h.before.agree h.code h.step
  exact SiteOutput.ofAfter out ((FlagSet.empty _).project dead)

theorem restore (p : Horizon r k t) (stack : StackStep) (i : Nat)
    (pin : Slice image i [0x5d])
    (size : siteLength i = 1 := by rfl)
    (access : siteAccess i = .pop := by rfl)
    (dead : Enough 0 (liveOut i) := by decide) : ExecutesSite r t i := by
  intro j s u bytes h
  have eq := h.bytes pin size
  subst bytes
  have operand : OperandBytes s (stackPtr s) 8 := by
    have ok := h.operand
    rw [access] at ok
    exact ok
  have out := stack (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    (.pop 0x5d (by decide) operand.perms.1) (bootPin r)
    (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.root h.before.mapped h.ready h.before.agree h.code h.step
  exact SiteOutput.ofAfter out ((FlagSet.empty _).project dead)

theorem call (p : Horizon r k t) (calls : CallRelStep) (i : Nat) (disp : BitVec 32)
    (pin : Slice image i (encodeCallRel32 disp))
    (size : siteLength i = (encodeCallRel32 disp).length := by rfl)
    (access : siteAccess i = .push := by rfl)
    (target : (branchTarget (pcAt i) 5 (disp.signExtend 64)).toNat < Virtual.ceiling := by decide)
    (dead : Enough 0 (liveOut i) := by decide) : ExecutesSite r t i := by
  intro j s u bytes h
  have eq := h.bytes pin size
  subst bytes
  have operand : OperandBytes s (pushAddr s) 8 := by
    have ok := h.operand
    rw [access] at ok
    exact ok
  have out := calls (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    disp (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.root h.before.mapped h.ready h.before.agree h.code
    (by rw [h.ip]; exact target) ⟨rfl,operand.perms.2⟩ h.step
  exact SiteOutput.ofAfter out ((FlagSet.empty _).project dead)

theorem syscall2Entry (p : Horizon r k t) (stack : StackStep) :
    SiteRange r t 0xee6 0xef3 := by
  have start : ExecutesSite r t 0xee6 :=
    save p stack 0xee6 (Ops.pinnedee6 (σ := Slot.Mem) (by decide))
  have frame : ExecutesSite r t 0xee7 :=
    move p 0xee7 0xe5 (Ops.pinnedee7 (σ := Slot.Mem) (by decide))
  have num : ExecutesSite r t 0xeea :=
    move p 0xeea 0xf8 (Ops.pinnedeea (σ := Slot.Mem) (by decide))
  have arg1 : ExecutesSite r t 0xeed :=
    move p 0xeed 0xf7 (Ops.pinnedeed (σ := Slot.Mem) (by decide))
  have arg2 : ExecutesSite r t 0xef0 :=
    move p 0xef0 0xd6 (Ops.pinnedef0 (σ := Slot.Mem) (by decide))
  exact SiteRange.join (SiteRange.one (b := 0xee7) start (by decide +kernel))
    (SiteRange.join (SiteRange.one (b := 0xeea) frame (by decide +kernel))
      (SiteRange.join (SiteRange.one (b := 0xeed) num (by decide +kernel))
        (SiteRange.join (SiteRange.one (b := 0xef0) arg1 (by decide +kernel))
          (SiteRange.one (b := 0xef3) arg2 (by decide +kernel)))))

theorem pollAck (p : Horizon r k t) (calls : CallRelStep) : ExecutesSite r t 0x9e4 :=
  call p calls 0x9e4 0x50e (Ops.pinned9e4 (σ := Slot.Mem) (by decide))

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HelperSites
