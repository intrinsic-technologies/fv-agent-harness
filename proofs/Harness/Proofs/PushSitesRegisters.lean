import Harness.Proofs.ProcessTransportFormAckRegs
import Harness.Proofs.ProcessTransportPushOps
import Harness.Proofs.ProcessSlotRegLogicSpec

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.PushSites
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView
open _root_.Harness.Proofs.ProcessSlotTransport
open JobChannel.Startup JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

variable {r : KernelRun} {k t i : Nat}

theorem sitecfc (p : Horizon r k t) (run : RegAluSteps) : ExecutesSite r t 0xcfc :=
  aluSite run p (raw := [0x83, 0xc0, 0xfc])
    (Ops.pinnedcfc (σ := Slot.Mem) (by decide))
    (.add_r32_imm8 0xc0 0xfc (by decide) (by decide))

theorem sitecff (p : Horizon r k t) (run : RegLogicSteps) : ExecutesSite r t 0xcff := by
  intro j s u bytes h
  have pin : Slice image 0xcff [0x31, 0xdb] := Ops.pinnedcff (σ := Slot.Mem) (by decide)
  have eq := h.bytes pin
  subst bytes
  have out := run (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    (.xor_r32_r32 0xdb (by decide)) (bootPin r)
    (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.mapped h.ready h.before.agree h.code h.step
  have defined : FlagSet 128 (logicKnown (knownAt s.RIP)) := FlagSet.sf rfl
  exact SiteOutput.ofAfter out (defined.project (by decide))

theorem sited01 (p : Horizon r k t) (run : RegAluSteps) : ExecutesSite r t 0xd01 :=
  aluSite run p (raw := [0x83, 0xf8, 0xfe])
    (Ops.pinnedd01 (σ := Slot.Mem) (by decide))
    (.cmp_r32_imm8 0xf8 0xfe (by decide) (by decide))

theorem sited10 (p : Horizon r k t) (run : RegMove.Transport) : ExecutesSite r t 0xd10 :=
  regMoveSite run p (raw := [0x89, 0xfa])
    (Ops.pinnedd10 (σ := Slot.Mem) (by decide))
    (.mov_r32_r32 0xfa (by decide))

theorem sited1f (p : Horizon r k t) (run : RegAluSteps) : ExecutesSite r t 0xd1f :=
  aluSite run p (raw := [0x48, 0x39, 0xd0])
    (Ops.pinnedd1f (σ := Slot.Mem) (by decide))
    (.cmp_r64_r64 0x48 0xd0 (by decide) (by decide))

theorem sited28 (p : Horizon r k t) (run : RegMove.Transport) : ExecutesSite r t 0xd28 :=
  regMoveSite run p (raw := [0x41, 0xbf, 0x00, 0x80, 0x00, 0x00])
    (Ops.pinnedd28 (σ := Slot.Mem) (by decide))
    (.mov_r32_imm32_rex 0x41 0xbf (by decide) (by decide) 0x8000)

theorem sited2e (p : Horizon r k t) (run : RegMove.Transport) : ExecutesSite r t 0xd2e :=
  regMoveSite run p (raw := [0x4c, 0x8d, 0x25, 0xeb, 0xe5, 0x02, 0x00])
    (Ops.pinnedd2e (σ := Slot.Mem) (by decide))
    (.lea_r64 0x4c (by decide) 4 (.rip 0x2e5eb) (by decide) (by decide) (by decide))

theorem sited3b (p : Horizon r k t) (run : RegAluSteps) : ExecutesSite r t 0xd3b :=
  aluSite run p (raw := [0x44, 0x39, 0xf9])
    (Ops.pinnedd3b (σ := Slot.Mem) (by decide))
    (.cmp_r32_r32_rex 0x44 0xf9 (by decide) (by decide))

theorem sited42 (p : Horizon r k t) (run : RegAluSteps) : ExecutesSite r t 0xd42 :=
  aluSite run p (raw := [0x29, 0xd1])
    (Ops.pinnedd42 (σ := Slot.Mem) (by decide))
    (.sub_r32_r32 0xd1 (by decide))

theorem sited4a (p : Horizon r k t) (run : RegAluSteps) : ExecutesSite r t 0xd4a :=
  aluSite run p (raw := [0x48, 0x29, 0xd0])
    (Ops.pinnedd4a (σ := Slot.Mem) (by decide))
    (.sub_r64_r64 0x48 0xd0 (by decide) (by decide))

theorem sited54 (p : Horizon r k t) (run : RegAluSteps) : ExecutesSite r t 0xd54 :=
  aluSite run p (raw := [0x48, 0x39, 0xf0])
    (Ops.pinnedd54 (σ := Slot.Mem) (by decide))
    (.cmp_r64_r64 0x48 0xf0 (by decide) (by decide))

theorem sited5b (p : Horizon r k t) (run : RegAluSteps) : ExecutesSite r t 0xd5b :=
  aluSite run p (raw := [0x48, 0x39, 0xc8])
    (Ops.pinnedd5b (σ := Slot.Mem) (by decide))
    (.cmp_r64_r64 0x48 0xc8 (by decide) (by decide))

theorem sited65 (p : Horizon r k t) (run : RegAluSteps) : ExecutesSite r t 0xd65 :=
  aluSite run p (raw := [0x4c, 0x01, 0xe2])
    (Ops.pinnedd65 (σ := Slot.Mem) (by decide))
    (.add_r64_r64 0x4c 0xe2 (by decide) (by decide))

theorem sited68 (p : Horizon r k t) (run : RegMove.Transport) : ExecutesSite r t 0xd68 :=
  regMoveSite run p (raw := [0xbe, 0x18, 0x00, 0x00, 0x00])
    (Ops.pinnedd68 (σ := Slot.Mem) (by decide))
    (.mov_r32_imm32 0xbe (by decide) 0x18)

theorem sited75 (p : Horizon r k t) (run : RegLogicSteps) : ExecutesSite r t 0xd75 := by
  intro j s u bytes h
  have pin : Slice image 0xd75 [0x85, 0xc0] := Ops.pinnedd75 (σ := Slot.Mem) (by decide)
  have eq := h.bytes pin
  subst bytes
  have out := run (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    (.test_r32_r32 0xc0 (by decide)) (bootPin r)
    (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.mapped h.ready h.before.agree h.code h.step
  have defined : FlagSet 128 (logicKnown (knownAt s.RIP)) := FlagSet.sf rfl
  exact SiteOutput.ofAfter out (defined.project (by decide))

theorem sited85 (p : Horizon r k t) (run : RegAluSteps) : ExecutesSite r t 0xd85 :=
  aluSite run p (raw := [0x39, 0xc1])
    (Ops.pinnedd85 (σ := Slot.Mem) (by decide))
    (.cmp_r32_r32 0xc1 (by decide))

theorem siteda8 (p : Horizon r k t) (run : RegAluSteps) : ExecutesSite r t 0xda8 :=
  aluSite run p (raw := [0x41, 0x01, 0xce])
    (Ops.pinnedda8 (σ := Slot.Mem) (by decide))
    (.add_r32_r32_rex 0x41 0xce (by decide) (by decide))

theorem sitedb2 (p : Horizon r k t) (run : RegMove.Transport) : ExecutesSite r t 0xdb2 :=
  regMoveSite run p (raw := [0x44, 0x89, 0xf2])
    (Ops.pinneddb2 (σ := Slot.Mem) (by decide))
    (.mov_r32_r32_rex 0x44 0xf2 (by decide) (by decide))

theorem sitedb5 (p : Horizon r k t) (run : RegAluSteps) : ExecutesSite r t 0xdb5 :=
  aluSite run p (raw := [0x29, 0xc2])
    (Ops.pinneddb5 (σ := Slot.Mem) (by decide))
    (.sub_r32_r32 0xc2 (by decide))

theorem sitedbe (p : Horizon r k t) (run : RegMove.Transport) : ExecutesSite r t 0xdbe :=
  regMoveSite run p (raw := [0x44, 0x89, 0xf7])
    (Ops.pinneddbe (σ := Slot.Mem) (by decide))
    (.mov_r32_r32_rex 0x44 0xf7 (by decide) (by decide))

theorem sitedc1 (p : Horizon r k t) (run : RegAluSteps) : ExecutesSite r t 0xdc1 :=
  aluSite run p (raw := [0x48, 0x39, 0xd0])
    (Ops.pinneddc1 (σ := Slot.Mem) (by decide))
    (.cmp_r64_r64 0x48 0xd0 (by decide) (by decide))

theorem sitedcc (p : Horizon r k t) (run : RegMove.Transport) : ExecutesSite r t 0xdcc :=
  regMoveSite run p (raw := [0xbb, 0xff, 0xff, 0xff, 0xff])
    (Ops.pinneddcc (σ := Slot.Mem) (by decide))
    (.mov_r32_imm32 0xbb (by decide) 0xffffffff)

theorem sitedd1 (p : Horizon r k t) (run : RegMove.Transport) : ExecutesSite r t 0xdd1 :=
  regMoveSite run p (raw := [0x89, 0xd8])
    (Ops.pinneddd1 (σ := Slot.Mem) (by decide))
    (.mov_r32_r32 0xd8 (by decide))

end JobChannel.HTTPS.Agent.ServiceElf.Transport.PushSites
