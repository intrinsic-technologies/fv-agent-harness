import Harness.Proofs.ProcessTransportFormFlags
import Harness.Proofs.ProcessTransportConnectOps
import Harness.Proofs.ProcessSlotRegMoveSpec
import Harness.Proofs.ProcessSlotRegAlu
import Harness.Proofs.ProcessSlotRegLogicSpec

set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView
open _root_.Harness.Proofs.ProcessSlotTransport
open JobChannel.Startup JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

variable {r : KernelRun} {k t : Nat}

theorem closebac (run : RegLogicSteps) (p : Horizon r k t) : ExecutesSite r t 0xbac := by
  intro j s u bytes h
  have pin : Slice image 0xbac [0x83, 0xe0, 0xfe] :=
    Ops.pinnedbac (σ := Slot.Mem) (by decide)
  have eq := h.bytes pin
  subst bytes
  have out := run (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    (.and_r32_imm8 0xe0 0xfe (by decide) (by decide))
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.mapped h.ready h.before.agree h.code h.step
  exact SiteOutput.ofAfter out ((FlagSet.empty _).project (by decide))

theorem closebaf (run : RegAluSteps) (p : Horizon r k t) : ExecutesSite r t 0xbaf := by
  intro j s u bytes h
  have pin : Slice image 0xbaf [0x83, 0xf8, 0x02] :=
    Ops.pinnedbaf (σ := Slot.Mem) (by decide)
  have eq := h.bytes pin
  subst bytes
  have out := run (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    (.cmp_r32_imm8 0xf8 0x2 (by decide) (by decide))
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.mapped h.ready h.before.agree h.code h.step
  exact SiteOutput.ofAfter out ((FlagSet.zf (by rfl)).project (by decide))

theorem closebb5 (run : RegMove.Transport) (p : Horizon r k t) : ExecutesSite r t 0xbb5 := by
  intro j s u bytes h
  have pin : Slice image 0xbb5 [0x48, 0x89, 0xe5] :=
    Ops.pinnedbb5 (σ := Slot.Mem) (by decide)
  have eq := h.bytes pin
  subst bytes
  have rule : RegMove.Step [0x48, 0x89, 0xe5] := run (.mov_r64_r64 0x48 0xe5 (by decide) (by decide))
  have out := rule (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.mapped h.ready h.before.agree h.code h.step
  exact SiteOutput.ofAfter out ((FlagSet.empty _).project (by decide))

theorem closebbf (run : RegMove.Transport) (p : Horizon r k t) : ExecutesSite r t 0xbbf := by
  intro j s u bytes h
  have pin : Slice image 0xbbf [0x48, 0x89, 0xc3] :=
    Ops.pinnedbbf (σ := Slot.Mem) (by decide)
  have eq := h.bytes pin
  subst bytes
  have rule : RegMove.Step [0x48, 0x89, 0xc3] := run (.mov_r64_r64 0x48 0xc3 (by decide) (by decide))
  have out := rule (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.mapped h.ready h.before.agree h.code h.step
  exact SiteOutput.ofAfter out ((FlagSet.empty _).project (by decide))

theorem closebc2 (run : RegAluSteps) (p : Horizon r k t) : ExecutesSite r t 0xbc2 := by
  intro j s u bytes h
  have pin : Slice image 0xbc2 [0x48, 0x81, 0xc3, 0x00, 0x94, 0x35, 0x77] :=
    Ops.pinnedbc2 (σ := Slot.Mem) (by decide)
  have eq := h.bytes pin
  subst bytes
  have out := run (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    (.add_r64_imm32 0x48 0xc3 0x77359400 (by decide) (by decide) (by decide))
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.mapped h.ready h.before.agree h.code h.step
  exact SiteOutput.ofAfter out ((FlagSet.empty _).project (by decide))

theorem closebdc (run : RegAluSteps) (p : Horizon r k t) : ExecutesSite r t 0xbdc := by
  intro j s u bytes h
  have pin : Slice image 0xbdc [0x48, 0x39, 0xd8] :=
    Ops.pinnedbdc (σ := Slot.Mem) (by decide)
  have eq := h.bytes pin
  subst bytes
  have out := run (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    (.cmp_r64_r64 0x48 0xd8 (by decide) (by decide))
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.mapped h.ready h.before.agree h.code h.step
  exact SiteOutput.ofAfter out ((FlagSet.single (i := 0) (by rfl)).project (by decide))

theorem closebe6 (run : RegLogicSteps) (p : Horizon r k t) : ExecutesSite r t 0xbe6 := by
  intro j s u bytes h
  have pin : Slice image 0xbe6 [0x85, 0xc0] :=
    Ops.pinnedbe6 (σ := Slot.Mem) (by decide)
  have eq := h.bytes pin
  subst bytes
  have out := run (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    (.test_r32_r32 0xc0 (by decide))
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.mapped h.ready h.before.agree h.code h.step
  exact SiteOutput.ofAfter out ((FlagSet.zf (by rfl)).project (by decide))

theorem closec03 (run : RegMove.Transport) (p : Horizon r k t) : ExecutesSite r t 0xc03 := by
  intro j s u bytes h
  have pin : Slice image 0xc03 [0xbe, 0x11, 0x00, 0x00, 0x00] :=
    Ops.pinnedc03 (σ := Slot.Mem) (by decide)
  have eq := h.bytes pin
  subst bytes
  have rule : RegMove.Step [0xbe, 0x11, 0x00, 0x00, 0x00] := run (.mov_r32_imm32 0xbe (by decide) 0x11)
  have out := rule (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.mapped h.ready h.before.agree h.code h.step
  exact SiteOutput.ofAfter out ((FlagSet.empty _).project (by decide))

theorem closec08 (run : RegLogicSteps) (p : Horizon r k t) : ExecutesSite r t 0xc08 := by
  intro j s u bytes h
  have pin : Slice image 0xc08 [0x31, 0xd2] :=
    Ops.pinnedc08 (σ := Slot.Mem) (by decide)
  have eq := h.bytes pin
  subst bytes
  have out := run (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    (.xor_r32_r32 0xd2 (by decide))
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.mapped h.ready h.before.agree h.code h.step
  exact SiteOutput.ofAfter out ((FlagSet.empty _).project (by decide))

theorem closec0a (run : RegLogicSteps) (p : Horizon r k t) : ExecutesSite r t 0xc0a := by
  intro j s u bytes h
  have pin : Slice image 0xc0a [0x31, 0xc9] :=
    Ops.pinnedc0a (σ := Slot.Mem) (by decide)
  have eq := h.bytes pin
  subst bytes
  have out := run (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    (.xor_r32_r32 0xc9 (by decide))
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.mapped h.ready h.before.agree h.code h.step
  exact SiteOutput.ofAfter out ((FlagSet.empty _).project (by decide))

theorem closec11 (run : RegAluSteps) (p : Horizon r k t) : ExecutesSite r t 0xc11 := by
  intro j s u bytes h
  have pin : Slice image 0xc11 [0x48, 0x83, 0xc4, 0x08] :=
    Ops.pinnedc11 (σ := Slot.Mem) (by decide)
  have eq := h.bytes pin
  subst bytes
  have out := run (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    (.add_r64_imm8 0x48 0xc4 0x8 (by decide) (by decide) (by decide))
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.mapped h.ready h.before.agree h.code h.step
  exact SiteOutput.ofAfter out ((FlagSet.empty _).project (by decide))

end JobChannel.HTTPS.Agent.ServiceElf.Transport
