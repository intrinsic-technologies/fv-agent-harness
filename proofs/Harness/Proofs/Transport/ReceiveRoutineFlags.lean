import Harness.Proofs.Transport.ReceiveRoutine
import Harness.Proofs.ProcessTransportFormAckRegs
import Harness.Proofs.ProcessSlotRegLogicSpec

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.RecvBlock.Routine
open _root_.Harness.Proofs.ProcessSlotTransport
open JobChannel.Startup JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

variable {r : KernelRun} {k t : Nat}

theorem at16a8 (cut : Horizon r k t) (alu : RegAluSteps) : ExecutesSite r t 0x16a8 :=
  aluSite alu cut (raw := [0x48,0x39,0xc8])
    (Ops.pinned16a8 (σ := Slot.Mem) (by decide))
    (.cmp_r64_r64 0x48 0xc8 (by decide) (by decide))

theorem at16b9 (cut : Horizon r k t) (alu : RegAluSteps) : ExecutesSite r t 0x16b9 :=
  aluSite alu cut (raw := [0x48,0x29,0xd1])
    (Ops.pinned16b9 (σ := Slot.Mem) (by decide))
    (.sub_r64_r64 0x48 0xd1 (by decide) (by decide))

theorem at16be (cut : Horizon r k t) (alu : RegAluSteps) : ExecutesSite r t 0x16be :=
  aluSite alu cut (raw := [0x48,0x81,0xc1,0x3f,0x42,0x0f,0])
    (Ops.pinned16be (σ := Slot.Mem) (by decide))
    (.add_r64_imm32 0x48 0xc1 0xf423f (by decide) (by decide) (by decide))

theorem at16e7 (cut : Horizon r k t) (alu : RegAluSteps) : ExecutesSite r t 0x16e7 :=
  aluSite alu cut (raw := [0x48,0x39,0xd8])
    (Ops.pinned16e7 (σ := Slot.Mem) (by decide))
    (.cmp_r64_r64 0x48 0xd8 (by decide) (by decide))

theorem at16b4 (cut : Horizon r k t) (logic : RegLogicSteps) : ExecutesSite r t 0x16b4 := by
  intro j s u bytes h
  have pin : Slice image 0x16b4 [0x48,0x85,0xd2] :=
    Ops.pinned16b4 (σ := Slot.Mem) (by decide)
  have eq := h.bytes pin
  subst bytes
  have out := logic (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    (.test_r64_r64 0x48 0xd2 (by decide) (by decide)) (bootPin r)
    (cut.cov.mono h.lt) h.before.user h.user h.event h.before.clear h.before.mapped
    h.ready h.before.agree h.code h.step
  exact SiteOutput.ofAfter out
    ((FlagSet.zf (known := logicKnown (knownAt s.RIP)) rfl).project (by decide))

theorem at16d5 (cut : Horizon r k t) (logic : RegLogicSteps) : ExecutesSite r t 0x16d5 := by
  intro j s u bytes h
  have pin : Slice image 0x16d5 [0x48,0xc1,0xea,0x12] :=
    Ops.pinned16d5 (σ := Slot.Mem) (by decide)
  have eq := h.bytes pin
  subst bytes
  have out := logic (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    (.shr_r64_imm8 0x48 0xea 0x12 (by decide) (by decide) (by decide)) (bootPin r)
    (cut.cov.mono h.lt) h.before.user h.user h.event h.before.clear h.before.mapped
    h.ready h.before.agree h.code h.step
  exact SiteOutput.ofAfter out ((FlagSet.empty _).project (by decide))

theorem at16f2 (cut : Horizon r k t) (logic : RegLogicSteps) : ExecutesSite r t 0x16f2 := by
  intro j s u bytes h
  have pin : Slice image 0x16f2 [0x48,0x85,0xc9] :=
    Ops.pinned16f2 (σ := Slot.Mem) (by decide)
  have eq := h.bytes pin
  subst bytes
  have out := logic (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    (.test_r64_r64 0x48 0xc9 (by decide) (by decide)) (bootPin r)
    (cut.cov.mono h.lt) h.before.user h.user h.event h.before.clear h.before.mapped
    h.ready h.before.agree h.code h.step
  exact SiteOutput.ofAfter out
    ((FlagSet.sf (known := logicKnown (knownAt s.RIP)) rfl).project (by decide))

end JobChannel.HTTPS.Agent.ServiceElf.Transport.RecvBlock.Routine
