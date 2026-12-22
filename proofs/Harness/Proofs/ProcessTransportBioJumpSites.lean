import Harness.Proofs.ProcessTransportFormFlags
import Harness.Proofs.ProcessTransportCursorSiteResult
import Harness.Proofs.ProcessTransportBioOps
import Harness.Proofs.ProcessSlotCondSpec
import Harness.Proofs.ProcessSlotJumpSpec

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

private theorem branch8Site (p : Horizon r k t) (step : JccRel8Step)
    (cc : BitVec 4) (disp : BitVec 8)
    (pin : Slice image i (jccOpcode8 cc :: immBytes 8 disp))
    (size : siteLength i = (jccOpcode8 cc :: immBytes 8 disp).length)
    (flags : KnownCondition (knownAt (pcAt i)) cc) (empty : liveOut i = 0)
    (limit : (branchTarget (pcAt i) 2 (disp.signExtend 64)).toNat < Virtual.ceiling) :
    ExecutesSite r t i := by
  intro j s u bytes h
  have eq := h.bytes pin size
  subst bytes
  have out := step (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u) (known := knownAt s.RIP)
    cc disp (by rw [h.ip]; exact flags) (by intro _; rw [h.ip]; exact limit)
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event
    h.before.clear h.before.mapped h.ready h.before.agree h.code h.step
  exact SiteOutput.ofAfter out ((FlagSet.empty _).project (by rw [empty]; decide))

private theorem branch32Site (p : Horizon r k t) (step : JccRel32Step)
    (cc : BitVec 4) (disp : BitVec 32)
    (pin : Slice image i (0x0F :: jccOpcode32 cc :: immBytes 32 disp))
    (size : siteLength i = (0x0F :: jccOpcode32 cc :: immBytes 32 disp).length)
    (flags : KnownCondition (knownAt (pcAt i)) cc) (empty : liveOut i = 0)
    (limit : (branchTarget (pcAt i) 6 (disp.signExtend 64)).toNat < Virtual.ceiling) :
    ExecutesSite r t i := by
  intro j s u bytes h
  have eq := h.bytes pin size
  subst bytes
  have out := step (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u) (known := knownAt s.RIP)
    cc disp (by rw [h.ip]; exact flags) (by intro _; rw [h.ip]; exact limit)
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event
    h.before.clear h.before.mapped h.ready h.before.agree h.code h.step
  exact SiteOutput.ofAfter out ((FlagSet.empty _).project (by rw [empty]; decide))

private theorem jumpSite (p : Horizon r k t) (step : JmpRel8Step) (disp : BitVec 8)
    (pin : Slice image i (0xeb :: immBytes 8 disp))
    (size : siteLength i = (0xeb :: immBytes 8 disp).length) (empty : liveOut i = 0)
    (limit : (branchTarget (pcAt i) 2 (disp.signExtend 64)).toNat < Virtual.ceiling) :
    ExecutesSite r t i := by
  intro j s u bytes h
  have eq := h.bytes pin size
  subst bytes
  have out := step (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    disp (by rw [h.ip]; exact limit)
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event
    h.before.clear h.before.mapped h.ready h.before.agree h.code h.step
  exact SiteOutput.ofAfter out ((FlagSet.empty _).project (by rw [empty]; decide))

theorem sitec7a (p : Horizon r k t) (step : CondStep) : ExecutesSite r t 0xc7a := by
  intro j s u bytes h
  have pin : Slice image 0xc7a [0x4c,0x0f,0x43,0xe0] :=
    Ops.pinnedc7a (σ := Slot.Mem) (by decide)
  have eq := h.bytes pin
  subst bytes
  have out := step (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u) (known := knownAt s.RIP)
    3 (.cmov64 0x4c 0xe0 (by decide) rfl) (by rw [h.ip]; intro f hf; cases f <;> revert hf <;> decide)
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event
    h.before.clear h.before.mapped h.ready h.before.agree h.code h.step
  exact SiteOutput.ofAfter out ((FlagSet.empty _).project (by decide))

theorem sitec35 (p : Horizon r k t) (step : JccRel32Step) : ExecutesSite r t 0xc35 :=
  branch32Site p step 2 0xaf (Ops.pinnedc35 (σ := Slot.Mem) (by decide))
    rfl (by intro f hf; cases f <;> revert hf <;> decide) (by decide) (by decide)

theorem sitec4f (p : Horizon r k t) (step : JccRel32Step) : ExecutesSite r t 0xc4f :=
  branch32Site p step 4 0x85 (Ops.pinnedc4f (σ := Slot.Mem) (by decide))
    rfl (by intro f hf; cases f <;> revert hf <;> decide) (by decide) (by decide)

theorem siteca1 (p : Horizon r k t) (step : JccRel8Step) : ExecutesSite r t 0xca1 :=
  branch8Site p step 8 0x2e (Ops.pinnedca1 (σ := Slot.Mem) (by decide))
    rfl (by intro f hf; cases f <;> revert hf <;> decide) (by decide) (by decide)

theorem sitecb4 (p : Horizon r k t) (step : JccRel8Step) : ExecutesSite r t 0xcb4 :=
  branch8Site p step 5 0xb (Ops.pinnedcb4 (σ := Slot.Mem) (by decide))
    rfl (by intro f hf; cases f <;> revert hf <;> decide) (by decide) (by decide)

theorem sitecbd (p : Horizon r k t) (step : JccRel8Step) : ExecutesSite r t 0xcbd :=
  branch8Site p step 9 0xe7 (Ops.pinnedcbd (σ := Slot.Mem) (by decide))
    rfl (by intro f hf; cases f <;> revert hf <;> decide) (by decide) (by decide)

theorem sitecbf (p : Horizon r k t) (step : JmpRel8Step) : ExecutesSite r t 0xcbf :=
  jumpSite p step 0x10 (Ops.pinnedcbf (σ := Slot.Mem) (by decide))
    rfl (by decide) (by decide)

theorem sitecca (p : Horizon r k t) (step : JccRel8Step) : ExecutesSite r t 0xcca :=
  branch8Site p step 2 0x9d (Ops.pinnedcca (σ := Slot.Mem) (by decide))
    rfl (by intro f hf; cases f <;> revert hf <;> decide) (by decide) (by decide)

theorem siteccf (p : Horizon r k t) (step : JmpRel8Step) : ExecutesSite r t 0xccf :=
  jumpSite p step 0xb (Ops.pinnedccf (σ := Slot.Mem) (by decide))
    rfl (by decide) (by decide)

theorem sitecd8 (p : Horizon r k t) (step : JmpRel8Step) : ExecutesSite r t 0xcd8 :=
  jumpSite p step 0x2 (Ops.pinnedcd8 (σ := Slot.Mem) (by decide))
    rfl (by decide) (by decide)

end JobChannel.HTTPS.Agent.ServiceElf.Transport.Bio
