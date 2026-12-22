import Harness.Proofs.ProcessTransportConnectSitesRange
import Harness.Proofs.ProcessTransportFormAckRead
import Harness.Proofs.ProcessTransportFormFlags
import Harness.Proofs.ProcessSlotStoreSpec
import Harness.Proofs.ProcessSlotStackSpec
import Harness.Proofs.ProcessSlotRegAlu

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.ConnectSites
open _root_.Harness.Proofs.ProcessSlotTransport
open JobChannel.Startup JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

variable {r : KernelRun} {k t i : Nat}

theorem movReg (p : Horizon r k t) (rex modrm : UInt8)
    (hrex : RexWPrefix rex.toBitVec) (hmod : modrmMod modrm = 3)
    (pin : Slice image i [rex,0x89,modrm]) (size : siteLength i = 3)
    (dead : liveOut i = 0) : ExecutesSite r t i := by
  intro j s u bytes h
  have eq := h.bytes pin size
  subst bytes
  have out := movRRStep (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    rex modrm hrex hmod (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event
    h.before.clear h.before.mapped h.ready h.before.agree h.code h.step
  exact SiteOutput.ofAfter out (noLiveOut dead _)

theorem address {s : Slot.CPU} {len n : Nat} {am : AddrMode}
    (access : (siteAccess i).Mapped s i len)
    (mode : siteAccess i = .data n am) (ip : s.RIP = pcAt i) :
    OperandBytes s (am.addr s (BitVec.add s.RIP (BitVec.ofNat 64 len))) n := by
  rw [ip]
  rw [mode] at access
  exact access

theorem load (p : Horizon r k t) (rex : UInt8) (hrex : RexWPrefix rex.toBitVec)
    (reg : BitVec 3) (am : AddrMode) (hv : am.Valid) (hx : rexX rex.toBitVec = am.rexX)
    (hb : rexB rex.toBitVec = am.rexB)
    (pin : Slice image i (rex :: 0x8b :: am.modrm reg :: am.tail))
    (size : siteLength i = 3 + am.tail.length)
    (mode : siteAccess i = .data 8 am) (dead : liveOut i = 0) : ExecutesSite r t i := by
  intro j s u bytes h
  have eq := h.bytes pin (by simp only [size, List.length_cons]; omega)
  subst bytes
  have access := h.operand
  rw [← h.size,size] at access
  have data := address access mode h.ip
  have out := loadStep (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u) (homeP := Slot.home)
    serviceSlotBase rex hrex reg am hv hx hb (bootPin r) (p.cov.mono h.lt)
    h.before.user h.user h.event h.before.clear h.before.root h.before.mapped
    h.ready h.before.agree h.code ⟨rfl, data.perms.1⟩ h.step
  exact SiteOutput.ofAfter out (noLiveOut dead _)

theorem store (p : Horizon r k t) (step : MovStoreStep) (rex : UInt8)
    (hrex : RexWPrefix rex.toBitVec) (reg : BitVec 3) (am : AddrMode)
    (hv : am.Valid) (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB)
    (pin : Slice image i (rex :: 0x89 :: am.modrm reg :: am.tail))
    (size : siteLength i = 3 + am.tail.length)
    (mode : siteAccess i = .data 8 am) (dead : liveOut i = 0) : ExecutesSite r t i := by
  intro j s u bytes h
  have eq := h.bytes pin (by simp only [size, List.length_cons]; omega)
  subst bytes
  have access := h.operand
  rw [← h.size,size] at access
  have data := address access mode h.ip
  have out := step (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    rex hrex reg am hv hx hb (bootPin r) (p.cov.mono h.lt)
    h.before.user h.user h.event h.before.clear h.before.root h.before.mapped
    h.ready h.before.agree h.code ⟨rfl, data.perms.2⟩ h.step
  exact SiteOutput.ofAfter out (noLiveOut dead _)

theorem stack (p : Horizon r k t) (step : StackStep) (enc : List UInt8)
    (form : ∀ s : Slot.CPU, (siteAccess i).Mapped s i enc.length → StackForm s enc)
    (pin : Slice image i enc) (size : siteLength i = enc.length) (dead : liveOut i = 0) :
    ExecutesSite r t i := by
  intro j s u bytes h
  have eq := h.bytes pin size
  subst bytes
  have out := step (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    (form s h.operand) (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event
    h.before.clear h.before.root h.before.mapped h.ready h.before.agree h.code h.step
  exact SiteOutput.ofAfter out (noLiveOut dead _)

theorem arithmetic (p : Horizon r k t) (step : RegAluSteps) {enc : List UInt8}
    (form : RegAlu enc false) (pin : Slice image i enc) (size : siteLength i = enc.length)
    (live : Enough 65 (liveOut i)) : ExecutesSite r t i := by
  intro j s u bytes h
  have eq := h.bytes pin size
  subst bytes
  have out := step (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    form (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event
    h.before.clear h.before.mapped h.ready h.before.agree h.code h.step
  exact SiteOutput.ofAfter out ((FlagSet.cfZf rfl rfl).project live)

end JobChannel.HTTPS.Agent.ServiceElf.Transport.ConnectSites
