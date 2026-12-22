import Harness.Proofs.ProcessTransportCursorSiteResult
import Harness.Proofs.ProcessTransportBioOps
import Harness.Proofs.ProcessTransportFormFlags
import Harness.Proofs.ProcessSlotRegAlu
import Harness.Proofs.ProcessSlotRegLogicSpec
import Harness.Proofs.ProcessSlotRegMoveSpec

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

private theorem aluSite (p : Horizon r k t) (step : RegAluSteps) {raw : List UInt8}
    (pin : Slice image i raw) (size : siteLength i = raw.length)
    (form : RegAlu raw false)
    (flags : Enough 65 (liveOut i)) : ExecutesSite r t i := by
  intro j s u bytes h
  have eq := h.bytes pin size
  subst bytes
  have out := step (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    form (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event
    h.before.clear h.before.mapped h.ready h.before.agree h.code h.step
  have live : FlagSet 65 (regAluFlags false (knownAt s.RIP)) := .cfZf rfl rfl
  exact SiteOutput.ofAfter out (live.project flags)

private theorem logicSite (p : Horizon r k t) (step : RegLogicSteps) {raw : List UInt8}
    (pin : Slice image i raw) (size : siteLength i = raw.length)
    (form : ∀ {s : Slot.CPU}, RegLogicEncoding (knownAt s.RIP) s raw (logicKnown (knownAt s.RIP)))
    (flags : Enough 192 (liveOut i)) : ExecutesSite r t i := by
  intro j s u bytes h
  have eq := h.bytes pin size
  subst bytes
  have out := step (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    (form (s := s)) (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event
    h.before.clear h.before.mapped h.ready h.before.agree h.code h.step
  have live : FlagSet 192 (logicKnown (knownAt s.RIP)) :=
    FlagSet.union (m := 64) (n := 128) (.zf rfl) (.sf rfl)
  exact SiteOutput.ofAfter out (live.project flags)

private theorem valueSite (p : Horizon r k t) (step : RegMove.Transport) {raw : List UInt8}
    (pin : Slice image i raw) (size : siteLength i = raw.length)
    (form : RegMove.Bytes raw)
    (flags : liveOut i = 0) : ExecutesSite r t i := by
  intro j s u bytes h
  have eq := h.bytes pin size
  subst bytes
  have move : RegMove.Step raw := step form
  have out := move (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event
    h.before.clear h.before.mapped h.ready h.before.agree h.code h.step
  exact SiteOutput.ofAfter out ((FlagSet.empty _).project (by rw [flags]; decide))

theorem sitec28 (p : Horizon r k t) (step : RegAluSteps) : ExecutesSite r t 0xc28 :=
  aluSite p step (raw := [0x83, 0xC1, 0xFC])
    (Ops.pinnedc28 (σ := Slot.Mem) (by decide)) rfl
    (.add_r32_imm8 0xc1 0xfc (by decide) (by decide)) (by decide)

theorem sitec2b (p : Horizon r k t) (step : RegMove.Transport) : ExecutesSite r t 0xc2b :=
  valueSite p step (raw := [0x48, 0xC7, 0xC0, 0xFF, 0xFF, 0xFF, 0xFF])
    (Ops.pinnedc2b (σ := Slot.Mem) (by decide)) rfl
    (.mov_r64_imm32 0x48 0xc0 (by decide) (by decide) (by decide) 0xffffffff) (by decide)

theorem sitec32 (p : Horizon r k t) (step : RegAluSteps) : ExecutesSite r t 0xc32 :=
  aluSite p step (raw := [0x83, 0xF9, 0xFE])
    (Ops.pinnedc32 (σ := Slot.Mem) (by decide)) rfl
    (.cmp_r32_imm8 0xf9 0xfe (by decide) (by decide)) (by decide)

theorem sitec4c (p : Horizon r k t) (step : RegLogicSteps) : ExecutesSite r t 0xc4c :=
  logicSite p step (raw := [0x48, 0x85, 0xF6])
    (Ops.pinnedc4c (σ := Slot.Mem) (by decide)) rfl
    (by intro s; exact .test_r64_r64 0x48 0xf6 (by decide) (by decide)) (by decide)

theorem sitec5f (p : Horizon r k t) (step : RegLogicSteps) : ExecutesSite r t 0xc5f :=
  logicSite p step (raw := [0x45, 0x31, 0xED])
    (Ops.pinnedc5f (σ := Slot.Mem) (by decide)) rfl
    (by intro s; exact .xor_r32_r32_rex 0x45 0xed (by decide) (by decide)) (by decide)

theorem sitec62 (p : Horizon r k t) (step : RegMove.Transport) : ExecutesSite r t 0xc62 :=
  valueSite p step (raw := [0x48, 0x8D, 0x0D, 0xB7, 0xE6, 0x02, 0x00])
    (Ops.pinnedc62 (σ := Slot.Mem) (by decide)) rfl
    (.lea_r64 0x48 (by decide) 1 (.rip 0x2e6b7) (by decide) (by decide) (by decide)) (by decide)

theorem sitec69 (p : Horizon r k t) (step : RegMove.Transport) : ExecutesSite r t 0xc69 :=
  valueSite p step (raw := [0xB8, 0x00, 0x00, 0x02, 0x00])
    (Ops.pinnedc69 (σ := Slot.Mem) (by decide)) rfl
    (.mov_r32_imm32 0xb8 (by decide) 0x20000) (by decide)

theorem sitec6e (p : Horizon r k t) (step : RegAluSteps) : ExecutesSite r t 0xc6e :=
  aluSite p step (raw := [0x48, 0x29, 0xF8])
    (Ops.pinnedc6e (σ := Slot.Mem) (by decide)) rfl
    (.sub_r64_r64 0x48 0xf8 (by decide) (by decide)) (by decide)

theorem sitec74 (p : Horizon r k t) (step : RegAluSteps) : ExecutesSite r t 0xc74 :=
  aluSite p step (raw := [0x4D, 0x29, 0xEC])
    (Ops.pinnedc74 (σ := Slot.Mem) (by decide)) rfl
    (.sub_r64_r64 0x4d 0xec (by decide) (by decide)) (by decide)

theorem sitec77 (p : Horizon r k t) (step : RegAluSteps) : ExecutesSite r t 0xc77 :=
  aluSite p step (raw := [0x49, 0x39, 0xC4])
    (Ops.pinnedc77 (σ := Slot.Mem) (by decide)) rfl
    (.cmp_r64_r64 0x49 0xc4 (by decide) (by decide)) (by decide)

theorem sitec81 (p : Horizon r k t) (step : RegAluSteps) : ExecutesSite r t 0xc81 :=
  aluSite p step (raw := [0x48, 0x01, 0xCF])
    (Ops.pinnedc81 (σ := Slot.Mem) (by decide)) rfl
    (.add_r64_r64 0x48 0xcf (by decide) (by decide)) (by decide)

theorem sitec87 (p : Horizon r k t) (step : RegMove.Transport) : ExecutesSite r t 0xc87 :=
  valueSite p step (raw := [0x4A, 0x8D, 0x34, 0x2A])
    (Ops.pinnedc87 (σ := Slot.Mem) (by decide)) rfl
    (.lea_r64 0x4a (by decide) 6 (.sib 2 (some 13) 0 .none) (by decide) (by decide) (by decide)) (by decide)

theorem sitec9f (p : Horizon r k t) (step : RegLogicSteps) : ExecutesSite r t 0xc9f :=
  logicSite p step (raw := [0x85, 0xC0])
    (Ops.pinnedc9f (σ := Slot.Mem) (by decide)) rfl
    (by intro s; exact .test_r32_r32 0xc0 (by decide)) (by decide)

theorem siteca3 (p : Horizon r k t) (step : RegAluSteps) : ExecutesSite r t 0xca3 :=
  aluSite p step (raw := [0x4D, 0x01, 0xE5])
    (Ops.pinnedca3 (σ := Slot.Mem) (by decide)) rfl
    (.add_r64_r64 0x4d 0xe5 (by decide) (by decide)) (by decide)

theorem sitecad (p : Horizon r k t) (step : RegAluSteps) : ExecutesSite r t 0xcad :=
  aluSite p step (raw := [0x48, 0x81, 0xFF, 0x00, 0x00, 0x02, 0x00])
    (Ops.pinnedcad (σ := Slot.Mem) (by decide)) rfl
    (.cmp_r64_imm32 0x48 0xff 0x20000 (by decide) (by decide) (by decide)) (by decide)

theorem sitecbb (p : Horizon r k t) (step : RegLogicSteps) : ExecutesSite r t 0xcbb :=
  logicSite p step (raw := [0x85, 0xC0])
    (Ops.pinnedcbb (σ := Slot.Mem) (by decide)) rfl
    (by intro s; exact .test_r32_r32 0xc0 (by decide)) (by decide)

theorem sitecc1 (p : Horizon r k t) (step : RegAluSteps) : ExecutesSite r t 0xcc1 :=
  aluSite p step (raw := [0x4D, 0x39, 0xF5])
    (Ops.pinnedcc1 (σ := Slot.Mem) (by decide)) rfl
    (.cmp_r64_r64 0x4d 0xf5 (by decide) (by decide)) (by decide)

theorem sitecd1 (p : Horizon r k t) (step : RegMove.Transport) : ExecutesSite r t 0xcd1 :=
  valueSite p step (raw := [0x48, 0xC7, 0xC0, 0xFF, 0xFF, 0xFF, 0xFF])
    (Ops.pinnedcd1 (σ := Slot.Mem) (by decide)) rfl
    (.mov_r64_imm32 0x48 0xc0 (by decide) (by decide) (by decide) 0xffffffff) (by decide)

theorem sitecda (p : Horizon r k t) (step : RegLogicSteps) : ExecutesSite r t 0xcda :=
  logicSite p step (raw := [0x31, 0xC0])
    (Ops.pinnedcda (σ := Slot.Mem) (by decide)) rfl
    (by intro s; exact .xor_r32_r32 0xc0 (by decide)) (by decide)

theorem sitecdc (p : Horizon r k t) (step : RegAluSteps) : ExecutesSite r t 0xcdc :=
  aluSite p step (raw := [0x48, 0x83, 0xC4, 0x08])
    (Ops.pinnedcdc (σ := Slot.Mem) (by decide)) rfl
    (.add_r64_imm8 0x48 0xc4 0x8 (by decide) (by decide) (by decide)) (by decide)

end JobChannel.HTTPS.Agent.ServiceElf.Transport.Bio
