import Harness.Proofs.ProcessTransportConnectSitesSteps
import Harness.Proofs.ProcessSlotCallSpec
import Harness.Proofs.ProcessSlotRetSpec
import Harness.Proofs.ProcessSlotJumpSpec
import Harness.Proofs.ProcessSlotCondSpec
import Harness.Proofs.ProcessTransportConnectOps

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2200000
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.ConnectSites
open _root_.Harness.Proofs.ProcessSlotTransport
open JobChannel.Startup JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

variable {r : KernelRun} {k t i : Nat}

theorem call (p : Horizon r k t) (step : CallRelStep) (disp : BitVec 32)
    (pin : Slice image i (encodeCallRel32 disp))
    (size : siteLength i = (encodeCallRel32 disp).length)
    (mode : siteAccess i = .push)
    (target : (branchTarget (pcAt i) 5 (disp.signExtend 64)).toNat < Virtual.ceiling)
    (dead : liveOut i = 0) : ExecutesSite r t i := by
  intro j s u bytes h
  have eq := h.bytes pin size
  subst bytes
  have access := h.operand
  rw [mode] at access
  have data : OperandBytes s (pushAddr s) 8 := access
  have out := step (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    disp (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event
    h.before.clear h.before.root h.before.mapped h.ready h.before.agree
    h.code (by rw [h.ip]; exact target) ⟨rfl, data.perms.2⟩ h.step
  exact SiteOutput.ofAfter out (noLiveOut dead _)

theorem ret (p : Horizon r k t) (step : RetStep)
    (pin : Slice image i [0xc3]) (size : siteLength i = 1)
    (mode : siteAccess i = .ret)
    (dead : liveOut i = 0) : ExecutesSite r t i := by
  intro j s u bytes h
  have eq := h.bytes pin size
  subst bytes
  have access := h.operand
  rw [mode] at access
  have data : OperandBytes s (stackPtr s) 8 ∧ (stackTop s).toNat < memoryLimit Slot.Mem :=
    access
  have out := step (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event
    h.before.clear h.before.root h.before.mapped h.ready h.before.agree
    h.code ⟨⟨rfl, data.1.perms.1⟩, data.2⟩ h.step
  exact SiteOutput.ofAfter out (noLiveOut dead _)

def reads (i : Nat) (cc : BitVec 4) : Bool :=
  (X86Proofs.Lift.condFlags cc).all fun f => knownAt (pcAt i) (statusBit f)

theorem readsAt {s : Slot.CPU} {cc : BitVec 4} (ip : s.RIP = pcAt i) (ok : reads i cc = true) :
    KnownCondition (knownAt s.RIP) cc := by
  rw [ip]
  unfold reads at ok
  exact List.all_eq_true.mp ok

theorem branch (p : Horizon r k t) (step : JccRel8Step) (cc : BitVec 4) (disp : BitVec 8)
    (pin : Slice image i (jccOpcode8 cc :: immBytes 8 disp)) (size : siteLength i = 2)
    (flags : reads i cc = true)
    (target : (branchTarget (pcAt i) 2 (disp.signExtend 64)).toNat < Virtual.ceiling)
    (dead : liveOut i = 0) : ExecutesSite r t i := by
  intro j s u bytes h
  have eq := h.bytes pin size
  subst bytes
  have out := step (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u) (known := knownAt s.RIP)
    cc disp (readsAt h.ip flags) (fun _ => by rw [h.ip]; exact target)
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event
    h.before.clear h.before.mapped h.ready h.before.agree h.code h.step
  exact SiteOutput.ofAfter out (noLiveOut dead _)

theorem jump (p : Horizon r k t) (step : JmpRel8Step) (disp : BitVec 8)
    (pin : Slice image i (0xeb :: immBytes 8 disp)) (size : siteLength i = 2)
    (target : (branchTarget (pcAt i) 2 (disp.signExtend 64)).toNat < Virtual.ceiling)
    (dead : liveOut i = 0) : ExecutesSite r t i := by
  intro j s u bytes h
  have eq := h.bytes pin size
  subst bytes
  have out := step (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    disp (by rw [h.ip]; exact target)
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event
    h.before.clear h.before.mapped h.ready h.before.agree h.code h.step
  exact SiteOutput.ofAfter out (noLiveOut dead _)

theorem shortSeed (p : Horizon r k t) (step : JccRel32Step) : ExecutesSite r t 0x2c9 := by
  intro j s u bytes h
  have pin : Slice image 0x2c9 [0x0f,0x85,0xe8,0,0,0] :=
    Ops.pinned2c9 (σ := Slot.Mem) (by decide)
  have eq := h.bytes pin
  subst bytes
  have out := step (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u) (known := knownAt s.RIP)
    5 0xe8 (readsAt h.ip (by decide)) (fun _ => by rw [h.ip]; decide)
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event
    h.before.clear h.before.mapped h.ready h.before.agree h.code h.step
  exact SiteOutput.ofAfter out (noLiveOut (by decide) _)

theorem setResult (p : Horizon r k t) (step : CondStep) : ExecutesSite r t 0x3c5 := by
  intro j s u bytes h
  have pin : Slice image 0x3c5 [0x0f,0x95,0xc0] :=
    Ops.pinned3c5 (σ := Slot.Mem) (by decide)
  have eq := h.bytes pin
  subst bytes
  have out := step (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u) (known := knownAt s.RIP)
    5 (.set8 0xc0 (by decide) (by decide)) (readsAt h.ip (by decide))
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event
    h.before.clear h.before.mapped h.ready h.before.agree h.code h.step
  exact SiteOutput.ofAfter out (noLiveOut (by decide) _)

end JobChannel.HTTPS.Agent.ServiceElf.Transport.ConnectSites
