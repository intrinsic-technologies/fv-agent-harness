import Harness.Proofs.ProcessSlotRegLogicSpec
import Harness.Proofs.ProcessSlotRegMoveSpec
import Harness.Proofs.ProcessTransportSendOps
import Harness.Proofs.ProcessTransportFormFlags
import Harness.Proofs.ProcessSlotRegAlu
import Harness.Proofs.ProcessSlotStackSpec

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.Sender
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView
open _root_.Harness.Proofs.ProcessSlotTransport
open JobChannel.Startup JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

variable {r : KernelRun} {k t i : Nat} {bs : List UInt8}

theorem arithmetic (p : Horizon r k t) (alu : RegAluSteps) {keep : Bool}
    (form : RegAlu bs keep) (pin : Slice image i bs)
    (size : siteLength i = bs.length := by rfl)
    (live : Enough (if keep then 64 else 65) (liveOut i) := by decide) :
    ExecutesSite r t i := by
  intro j s u bytes h
  have eq := h.bytes pin size
  subst bytes
  have out := alu (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    form (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.mapped h.ready h.before.agree h.code h.step
  have mask : FlagSet (if keep then 64 else 65) (regAluFlags keep (knownAt s.RIP)) := by
    cases keep
    · exact FlagSet.cfZf rfl rfl
    · exact FlagSet.zf rfl
  exact SiteOutput.ofAfter out (mask.project live)

theorem stack (p : Horizon r k t) (run : StackStep) (pin : Slice image i bs)
    (form : ∀ s : Slot.CPU, (siteAccess i).Mapped s i bs.length → StackForm s bs)
    (size : siteLength i = bs.length := by rfl)
    (live : Enough 0 (liveOut i) := by decide) : ExecutesSite r t i := by
  intro j s u bytes h
  have eq := h.bytes pin size
  subst bytes
  have out := run (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    (form s h.operand) (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.root h.before.mapped h.ready h.before.agree h.code h.step
  exact SiteOutput.ofAfter out ((FlagSet.empty _).project live)

theorem move (p : Horizon r k t) (run : RegMove.Transport) (form : RegMove.Bytes bs)
    (pin : Slice image i bs) (size : siteLength i = bs.length := by rfl)
    (live : Enough (needed (pcAt i)) (liveOut i) := by decide) : ExecutesSite r t i := by
  intro j s u bytes h
  have eq := h.bytes pin size
  subst bytes
  have out := run form (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.mapped h.ready h.before.agree h.code h.step
  refine SiteOutput.ofAfter out ?_
  rw [h.ip]
  exact fun _ hit => live.bit hit

theorem logic (p : Horizon r k t) (run : RegLogicSteps) (mask : BitVec 64)
    (pin : Slice image i bs)
    (form : ∀ s : Slot.CPU, ∃ next, RegLogicEncoding (knownAt s.RIP) s bs next ∧ FlagSet mask next)
    (size : siteLength i = bs.length := by rfl)
    (live : Enough mask (liveOut i) := by decide) : ExecutesSite r t i := by
  intro j s u bytes h
  have eq := h.bytes pin size
  subst bytes
  obtain ⟨next,enc,flags⟩ := form s
  have out := run (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    enc (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.mapped h.ready h.before.agree h.code h.step
  exact SiteOutput.ofAfter out (flags.project live)

end JobChannel.HTTPS.Agent.ServiceElf.Transport.Sender
