import Harness.Proofs.ProcessTransportFormFlags
import Harness.Proofs.ProcessTransportPollAckOps
import Harness.Proofs.ProcessSlotRegAlu
import Harness.Proofs.ProcessSlotRegMoveSpec

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView
open _root_.Harness.Proofs.ProcessSlotTransport
open JobChannel.Startup
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

variable {r : KernelRun} {k t i : Nat} {raw : List UInt8}

theorem aluSite (alu : RegAluSteps) (p : Horizon r k t)
    (pin : Slice image i raw) (form : RegAlu raw false)
    (size : siteLength i = raw.length := by rfl)
    (mask : Enough 65 (liveOut i) := by decide) : ExecutesSite r t i := by
  intro j s u bytes h
  have eq := h.bytes pin size
  subst bytes
  have out := alu (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u) form (bootPin r)
    (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.mapped h.ready h.before.agree h.code h.step
  exact SiteOutput.ofAfter out
    ((FlagSet.cfZf (known := regAluFlags false (knownAt s.RIP)) rfl rfl).project mask)

theorem regMoveSite (move : RegMove.Transport) (p : Horizon r k t)
    (pin : Slice image i raw) (form : RegMove.Bytes raw)
    (size : siteLength i = raw.length := by rfl)
    (mask : Enough 0 (liveOut i) := by decide) : ExecutesSite r t i := by
  intro j s u bytes h
  have eq := h.bytes pin size
  subst bytes
  have out := move form (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u) (bootPin r)
    (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.mapped h.ready h.before.agree h.code h.step
  exact SiteOutput.ofAfter out ((FlagSet.empty _).project mask)

theorem ackEFD (move : RegMove.Transport) (p : Horizon r k t) : ExecutesSite r t 0xefd :=
  regMoveSite move p (raw := [0x89, 0xF8])
    (Ops.pinnedefd (σ := Slot.Mem) (by decide))
    (.mov_r32_r32 0xf8 (by decide))

theorem ackEFF (alu : RegAluSteps) (p : Horizon r k t) : ExecutesSite r t 0xeff :=
  aluSite alu p (raw := [0x29, 0xC8])
    (Ops.pinnedeff (σ := Slot.Mem) (by decide))
    (.sub_r32_r32 0xc8 (by decide))

theorem ackF09 (alu : RegAluSteps) (p : Horizon r k t) : ExecutesSite r t 0xf09 :=
  aluSite alu p (raw := [0x29, 0xCA])
    (Ops.pinnedf09 (σ := Slot.Mem) (by decide))
    (.sub_r32_r32 0xca (by decide))

theorem ackF0B (alu : RegAluSteps) (p : Horizon r k t) : ExecutesSite r t 0xf0b :=
  aluSite alu p (raw := [0x39, 0xD0])
    (Ops.pinnedf0b (σ := Slot.Mem) (by decide))
    (.cmp_r32_r32 0xd0 (by decide))

theorem ackF16 (move : RegMove.Transport) (p : Horizon r k t) : ExecutesSite r t 0xf16 :=
  regMoveSite move p (raw := [0x89, 0xFB])
    (Ops.pinnedf16 (σ := Slot.Mem) (by decide))
    (.mov_r32_r32 0xfb (by decide))

theorem ackF18 (move : RegMove.Transport) (p : Horizon r k t) : ExecutesSite r t 0xf18 :=
  regMoveSite move p (raw := [0x41, 0x89, 0xC6])
    (Ops.pinnedf18 (σ := Slot.Mem) (by decide))
    (.mov_r32_r32_rex 0x41 0xc6 (by decide) (by decide))

theorem ackF1B (move : RegMove.Transport) (p : Horizon r k t) : ExecutesSite r t 0xf1b :=
  regMoveSite move p (raw := [0x48, 0x8D, 0x3D, 0xFE, 0xE3, 0x02, 0x00])
    (Ops.pinnedf1b (σ := Slot.Mem) (by decide))
    (.lea_r64 0x48 (by decide) 7 (.rip 0x2e3fe) (by decide) (by decide) (by decide))

theorem ackF22 (move : RegMove.Transport) (p : Horizon r k t) : ExecutesSite r t 0xf22 :=
  regMoveSite move p (raw := [0x4A, 0x8D, 0x34, 0x37])
    (Ops.pinnedf22 (σ := Slot.Mem) (by decide))
    (.lea_r64 0x4a (by decide) 6 (.sib 7 (some 14) 0 .none) (by decide) (by decide) (by decide))

theorem ackF2D (alu : RegAluSteps) (p : Horizon r k t) : ExecutesSite r t 0xf2d :=
  aluSite alu p (raw := [0x4C, 0x29, 0xF2])
    (Ops.pinnedf2d (σ := Slot.Mem) (by decide))
    (.sub_r64_r64 0x4c 0xf2 (by decide) (by decide))

end JobChannel.HTTPS.Agent.ServiceElf.Transport
