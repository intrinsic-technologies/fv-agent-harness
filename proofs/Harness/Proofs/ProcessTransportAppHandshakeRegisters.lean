import Harness.Proofs.ProcessSlotRegMoveSpec
import Harness.Proofs.ProcessSlotRegLogicSpec
import Harness.Proofs.ProcessSlotRegAlu
import Harness.Proofs.ProcessTransportFormFlags
import Harness.Proofs.ServiceElfOpsSecure

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2200000
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.AppHandshake
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView
open _root_.Harness.Proofs.ProcessSlotTransport
open JobChannel.Startup JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

variable {r : KernelRun} {k t : Nat}

theorem site1568 (p : Horizon r k t) (rule : RegLogicSteps) : ExecutesSite r t 0x1568 := by
  intro j s u bytes h
  have pin : Slice image 0x1568 [0x85, 0xc0] :=
    Ops.pinned1568 (σ := Slot.Mem) (by decide)
  have eq := h.bytes pin
  subst bytes
  have out := rule (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    (.test_r32_r32 0xc0 (by decide))
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.mapped h.ready h.before.agree h.code h.step
  exact SiteOutput.ofAfter out
    ((FlagSet.zf (known := logicKnown (knownAt s.RIP)) rfl).project (by decide))

theorem site1577 (p : Horizon r k t) (rule : RegMove.Transport) : ExecutesSite r t 0x1577 := by
  intro j s u bytes h
  have pin : Slice image 0x1577 [0x48, 0x8d, 0x3d, 0xb2, 0xeb, 0x15, 0x00] :=
    Ops.pinned1577 (σ := Slot.Mem) (by decide)
  have eq := h.bytes pin
  subst bytes
  have out := rule (.lea_r64 0x48 (by decide) 7 (.rip 0x15ebb2) (by decide) (by decide) (by decide)) (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.mapped h.ready h.before.agree h.code h.step
  exact SiteOutput.ofAfter out ((FlagSet.empty _).project (by decide))

theorem site1583 (p : Horizon r k t) (rule : RegLogicSteps) : ExecutesSite r t 0x1583 := by
  intro j s u bytes h
  have pin : Slice image 0x1583 [0x85, 0xc0] :=
    Ops.pinned1583 (σ := Slot.Mem) (by decide)
  have eq := h.bytes pin
  subst bytes
  have out := rule (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    (.test_r32_r32 0xc0 (by decide))
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.mapped h.ready h.before.agree h.code h.step
  exact SiteOutput.ofAfter out
    ((FlagSet.zf (known := logicKnown (knownAt s.RIP)) rfl).project (by decide))

theorem site158c (p : Horizon r k t) (rule : RegLogicSteps) : ExecutesSite r t 0x158c := by
  intro j s u bytes h
  have pin : Slice image 0x158c [0x48, 0x85, 0xc0] :=
    Ops.pinned158c (σ := Slot.Mem) (by decide)
  have eq := h.bytes pin
  subst bytes
  have out := rule (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    (.test_r64_r64 0x48 0xc0 (by decide) (by decide))
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.mapped h.ready h.before.agree h.code h.step
  exact SiteOutput.ofAfter out
    ((FlagSet.zf (known := logicKnown (knownAt s.RIP)) rfl).project (by decide))

theorem site15af (p : Horizon r k t) (rule : RegMove.Transport) : ExecutesSite r t 0x15af := by
  intro j s u bytes h
  have pin : Slice image 0x15af [0x48, 0x8d, 0x3d, 0x7a, 0xeb, 0x15, 0x00] :=
    Ops.pinned15af (σ := Slot.Mem) (by decide)
  have eq := h.bytes pin
  subst bytes
  have out := rule (.lea_r64 0x48 (by decide) 7 (.rip 0x15eb7a) (by decide) (by decide) (by decide)) (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.mapped h.ready h.before.agree h.code h.step
  exact SiteOutput.ofAfter out ((FlagSet.empty _).project (by decide))

theorem site15bb (p : Horizon r k t) (rule : RegLogicSteps) : ExecutesSite r t 0x15bb := by
  intro j s u bytes h
  have pin : Slice image 0x15bb [0x85, 0xc0] :=
    Ops.pinned15bb (σ := Slot.Mem) (by decide)
  have eq := h.bytes pin
  subst bytes
  have out := rule (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    (.test_r32_r32 0xc0 (by decide))
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.mapped h.ready h.before.agree h.code h.step
  exact SiteOutput.ofAfter out
    ((FlagSet.zf (known := logicKnown (knownAt s.RIP)) rfl).project (by decide))

theorem site15bf (p : Horizon r k t) (rule : RegMove.Transport) : ExecutesSite r t 0x15bf := by
  intro j s u bytes h
  have pin : Slice image 0x15bf [0x48, 0x8d, 0x3d, 0x6a, 0xeb, 0x15, 0x00] :=
    Ops.pinned15bf (σ := Slot.Mem) (by decide)
  have eq := h.bytes pin
  subst bytes
  have out := rule (.lea_r64 0x48 (by decide) 7 (.rip 0x15eb6a) (by decide) (by decide) (by decide)) (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.mapped h.ready h.before.agree h.code h.step
  exact SiteOutput.ofAfter out ((FlagSet.empty _).project (by decide))

theorem site15cb (p : Horizon r k t) (rule : RegLogicSteps) : ExecutesSite r t 0x15cb := by
  intro j s u bytes h
  have pin : Slice image 0x15cb [0x48, 0x85, 0xc0] :=
    Ops.pinned15cb (σ := Slot.Mem) (by decide)
  have eq := h.bytes pin
  subst bytes
  have out := rule (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    (.test_r64_r64 0x48 0xc0 (by decide) (by decide))
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.mapped h.ready h.before.agree h.code h.step
  exact SiteOutput.ofAfter out
    ((FlagSet.zf (known := logicKnown (knownAt s.RIP)) rfl).project (by decide))

theorem site15d0 (p : Horizon r k t) (rule : RegMove.Transport) : ExecutesSite r t 0x15d0 := by
  intro j s u bytes h
  have pin : Slice image 0x15d0 [0x48, 0x8d, 0x3d, 0x59, 0xeb, 0x15, 0x00] :=
    Ops.pinned15d0 (σ := Slot.Mem) (by decide)
  have eq := h.bytes pin
  subst bytes
  have out := rule (.lea_r64 0x48 (by decide) 7 (.rip 0x15eb59) (by decide) (by decide) (by decide)) (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.mapped h.ready h.before.agree h.code h.step
  exact SiteOutput.ofAfter out ((FlagSet.empty _).project (by decide))

theorem site15dc (p : Horizon r k t) (rule : RegLogicSteps) : ExecutesSite r t 0x15dc := by
  intro j s u bytes h
  have pin : Slice image 0x15dc [0x48, 0x85, 0xc0] :=
    Ops.pinned15dc (σ := Slot.Mem) (by decide)
  have eq := h.bytes pin
  subst bytes
  have out := rule (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    (.test_r64_r64 0x48 0xc0 (by decide) (by decide))
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.mapped h.ready h.before.agree h.code h.step
  exact SiteOutput.ofAfter out
    ((FlagSet.zf (known := logicKnown (knownAt s.RIP)) rfl).project (by decide))

theorem site15e1 (p : Horizon r k t) (rule : RegMove.Transport) : ExecutesSite r t 0x15e1 := by
  intro j s u bytes h
  have pin : Slice image 0x15e1 [0x48, 0x8d, 0x35, 0x02, 0x5c, 0x02, 0x00] :=
    Ops.pinned15e1 (σ := Slot.Mem) (by decide)
  have eq := h.bytes pin
  subst bytes
  have out := rule (.lea_r64 0x48 (by decide) 6 (.rip 0x25c02) (by decide) (by decide) (by decide)) (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.mapped h.ready h.before.agree h.code h.step
  exact SiteOutput.ofAfter out ((FlagSet.empty _).project (by decide))

theorem site15e8 (p : Horizon r k t) (rule : RegMove.Transport) : ExecutesSite r t 0x15e8 := by
  intro j s u bytes h
  have pin : Slice image 0x15e8 [0x48, 0x89, 0xc7] :=
    Ops.pinned15e8 (σ := Slot.Mem) (by decide)
  have eq := h.bytes pin
  subst bytes
  have out := rule (.mov_r64_r64 0x48 0xc7 (by decide) (by decide)) (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.mapped h.ready h.before.agree h.code h.step
  exact SiteOutput.ofAfter out ((FlagSet.empty _).project (by decide))

theorem site15f0 (p : Horizon r k t) (rule : RegLogicSteps) : ExecutesSite r t 0x15f0 := by
  intro j s u bytes h
  have pin : Slice image 0x15f0 [0x85, 0xc0] :=
    Ops.pinned15f0 (σ := Slot.Mem) (by decide)
  have eq := h.bytes pin
  subst bytes
  have out := rule (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    (.test_r32_r32 0xc0 (by decide))
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.mapped h.ready h.before.agree h.code h.step
  exact SiteOutput.ofAfter out
    ((FlagSet.zf (known := logicKnown (knownAt s.RIP)) rfl).project (by decide))

theorem site15fb (p : Horizon r k t) (rule : RegMove.Transport) : ExecutesSite r t 0x15fb := by
  intro j s u bytes h
  have pin : Slice image 0x15fb [0xbb, 0x01, 0x00, 0x00, 0x00] :=
    Ops.pinned15fb (σ := Slot.Mem) (by decide)
  have eq := h.bytes pin
  subst bytes
  have out := rule (.mov_r32_imm32 0xbb (by decide) 0x1) (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.mapped h.ready h.before.agree h.code h.step
  exact SiteOutput.ofAfter out ((FlagSet.empty _).project (by decide))

theorem site1602 (p : Horizon r k t) (rule : RegLogicSteps) : ExecutesSite r t 0x1602 := by
  intro j s u bytes h
  have pin : Slice image 0x1602 [0x31, 0xdb] :=
    Ops.pinned1602 (σ := Slot.Mem) (by decide)
  have eq := h.bytes pin
  subst bytes
  have out := rule (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    (.xor_r32_r32 0xdb (by decide))
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.mapped h.ready h.before.agree h.code h.step
  exact SiteOutput.ofAfter out
    ((FlagSet.zf (known := logicKnown (knownAt s.RIP)) rfl).project (by decide))

theorem site1604 (p : Horizon r k t) (rule : RegMove.Transport) : ExecutesSite r t 0x1604 := by
  intro j s u bytes h
  have pin : Slice image 0x1604 [0x89, 0xd8] :=
    Ops.pinned1604 (σ := Slot.Mem) (by decide)
  have eq := h.bytes pin
  subst bytes
  have out := rule (.mov_r32_r32 0xd8 (by decide)) (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.mapped h.ready h.before.agree h.code h.step
  exact SiteOutput.ofAfter out ((FlagSet.empty _).project (by decide))

theorem site1606 (p : Horizon r k t) (rule : RegAluSteps) : ExecutesSite r t 0x1606 := by
  intro j s u bytes h
  have pin : Slice image 0x1606 [0x48, 0x83, 0xc4, 0x18] :=
    Ops.pinned1606 (σ := Slot.Mem) (by decide)
  have eq := h.bytes pin
  subst bytes
  have out := rule (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    (.add_r64_imm8 0x48 0xc4 0x18 (by decide) (by decide) (by decide))
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.mapped h.ready h.before.agree h.code h.step
  exact SiteOutput.ofAfter out ((FlagSet.empty _).project (by decide))

end JobChannel.HTTPS.Agent.ServiceElf.Transport.AppHandshake
