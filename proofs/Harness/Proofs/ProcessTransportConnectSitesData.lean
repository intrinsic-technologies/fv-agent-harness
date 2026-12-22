import Harness.Proofs.ProcessTransportConnectSitesSteps
import Harness.Proofs.ProcessSlotRegMoveSpec
import Harness.Proofs.ProcessSlotRegLogicSpec
import Harness.Proofs.ProcessSlotStoreForms
import Harness.Proofs.ProcessSlotLoadForms
import Harness.Proofs.ProcessSlotWriteAluSpec
import Harness.Proofs.ProcessSlotExtendForms
import Harness.Proofs.ProcessTransportConnectOps

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.ConnectSites
open _root_.Harness.Proofs.ProcessSlotTransport
open Kernel.Proofs.Direct.UserStepBus (StoreEncoding LoadForm)
open JobChannel.Startup JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

variable {r : KernelRun} {k t i : Nat} {enc : List UInt8}

theorem move (p : Horizon r k t) (step : RegMove.Transport)
    (form : RegMove.Bytes enc) (pin : Slice image i enc)
    (size : siteLength i = enc.length) (dead : liveOut i = 0) : ExecutesSite r t i := by
  intro j s u bytes h
  have eq := h.bytes pin size
  subst bytes
  have out := step form (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event
    h.before.clear h.before.mapped h.ready h.before.agree h.code h.step
  exact SiteOutput.ofAfter out (noLiveOut dead _)

theorem logic (p : Horizon r k t) (step : RegLogicSteps) (raw : List UInt8)
    (form : ∀ s : Slot.CPU, ∃ next, RegLogicEncoding (knownAt s.RIP) s raw next)
    (pin : Slice image i raw) (size : siteLength i = raw.length)
    (dead : liveOut i = 0) : ExecutesSite r t i := by
  intro j s u bytes h
  have eq := h.bytes pin size
  subst bytes
  obtain ⟨next,op⟩ := form s
  have out := step (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    op (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event
    h.before.clear h.before.mapped h.ready h.before.agree h.code h.step
  exact SiteOutput.ofAfter out (noLiveOut dead _)

theorem test (p : Horizon r k t) (step : RegLogicSteps) (raw : List UInt8)
    (form : ∀ s : Slot.CPU, RegLogicEncoding (knownAt s.RIP) s raw (logicKnown (knownAt s.RIP)))
    (pin : Slice image i raw) (size : siteLength i = raw.length)
    (live : Enough 192 (liveOut i)) : ExecutesSite r t i := by
  intro j s u bytes h
  have eq := h.bytes pin size
  subst bytes
  have out := step (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    (form s) (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event
    h.before.clear h.before.mapped h.ready h.before.agree h.code h.step
  have flags : FlagSet 192 (logicKnown (knownAt s.RIP)) :=
    FlagSet.union (m := 64) (n := 128) (.zf rfl) (.sf rfl)
  exact SiteOutput.ofAfter out (flags.project live)

theorem narrowStore (p : Horizon r k t) (step : StoreSteps) {am : AddrMode}
    {n len : Nat} {src : Operand n ⊕ BitVec n}
    (form : StoreEncoding am len enc n src) (pin : Slice image i enc)
    (size : siteLength i = enc.length) (length : enc.length = len)
    (mode : siteAccess i = .data (n / 8) am) (dead : liveOut i = 0) : ExecutesSite r t i := by
  intro j s u bytes h
  have eq := h.bytes pin size
  subst bytes
  have access := h.operand
  rw [length] at access
  have data := address access mode h.ip
  have out := step (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    form (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event
    h.before.clear h.before.root h.before.mapped h.ready h.before.agree
    h.code ⟨rfl, data.perms.2⟩ h.step
  exact SiteOutput.ofAfter out (noLiveOut dead _)

theorem narrowLoad (p : Horizon r k t) (step : LoadForms) {am : AddrMode}
    {n len : Nat} {dst : BitVec 5} {update : BitVec n → BitVec 64 → BitVec 64}
    (form : LoadForm enc am len n dst update) (pin : Slice image i enc)
    (size : siteLength i = enc.length) (length : enc.length = len)
    (mode : siteAccess i = .data (n / 8) am) (dead : liveOut i = 0) : ExecutesSite r t i := by
  intro j s u bytes h
  have eq := h.bytes pin size
  subst bytes
  have access := h.operand
  rw [length] at access
  have data := address access mode h.ip
  have out := step (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    form (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event
    h.before.clear h.before.root h.before.mapped h.ready h.before.agree
    h.code ⟨rfl, data.perms.1⟩ h.step
  exact SiteOutput.ofAfter out (noLiveOut dead _)

theorem seedPort (p : Horizon r k t) (ext : ExtendSteps) : ExecutesSite r t 0x2cf := by
  intro j s u bytes h
  have pin : Slice image 0x2cf [0x0f,0xb7,0x45,0xe2] :=
    Ops.pinned2cf (σ := Slot.Mem) (by decide)
  have eq := h.bytes pin
  subst bytes
  have data := address h.operand (am := .base 5 (.d8 0xe2)) (n := 2) rfl h.ip
  have out := ext.movzx_r32_m16 (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    0 (.base 5 (.d8 0xe2)) (by decide) (by decide) (by decide)
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event
    h.before.clear h.before.root h.before.mapped h.ready h.before.agree
    h.code ⟨rfl, data.perms.1⟩ h.step
  exact SiteOutput.ofAfter out (noLiveOut (by decide) _)

theorem increment (p : Horizon r k t) (step : WriteAluStep) : ExecutesSite r t 0x39b := by
  intro j s u bytes h
  have pin : Slice image 0x39b [0x48,0xff,0x05,0x4e,0xef,0x02,0x00] :=
    Ops.pinned39b (σ := Slot.Mem) (by decide)
  have eq := h.bytes pin
  subst bytes
  have data := address h.operand (am := .rip 0x2ef4e) (n := 8) rfl h.ip
  have out := step (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    .inc 0x48 (by decide) (.rip 0x2ef4e) (by decide) (by decide) (by decide)
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event
    h.before.clear h.before.root h.before.mapped h.ready h.before.agree
    h.code ⟨rfl, data.perms.2, data.perms.2.mem⟩ h.step
  exact SiteOutput.ofAfter out (noLiveOut (by decide) _)

end JobChannel.HTTPS.Agent.ServiceElf.Transport.ConnectSites
