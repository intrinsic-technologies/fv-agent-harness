import Harness.Proofs.ProcessTransportFormFlags
import Harness.Proofs.ProcessTransportRecvOps
import Harness.Proofs.ProcessTransportInitOps
import Harness.Proofs.ProcessSlotRegLogicSpec
import Harness.Proofs.ProcessSlotRegAlu

set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 2000000
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.RecvSite
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView
open _root_.Harness.Proofs.ProcessSlotTransport
open JobChannel.Startup JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

variable {r : KernelRun} {k t i : Nat}

private theorem arithmetic (run : RegAluSteps) (p : Horizon r k t)
    {bs : List UInt8} {keep : Bool} (pin : Slice image i bs)
    (enc : RegAlu bs keep) (size : siteLength i = bs.length := by rfl)
    (mask : Enough (if keep then 0 else 65) (liveOut i) := by decide) :
    ExecutesSite r t i := by
  intro j s u bytes h
  have eq := h.bytes pin size
  subst bytes
  have out := run (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    enc (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event
    h.before.clear h.before.mapped h.ready h.before.agree h.code h.step
  apply SiteOutput.ofAfter out
  apply FlagSet.project _ mask
  cases keep
  · exact FlagSet.cfZf rfl rfl
  · exact FlagSet.empty _

private theorem logic (run : RegLogicSteps) (p : Horizon r k t)
    {bs : List UInt8} (pin : Slice image i bs)
    (enc : ∀ (s : Slot.CPU) known, RegLogicEncoding known s bs (logicKnown known))
    (size : siteLength i = bs.length := by rfl)
    (mask : Enough 192 (liveOut i) := by decide) :
    ExecutesSite r t i := by
  intro j s u bytes h
  have eq := h.bytes pin size
  subst bytes
  have out := run (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    (enc s (knownAt s.RIP)) (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event
    h.before.clear h.before.mapped h.ready h.before.agree h.code h.step
  have bits : FlagSet 192 (logicKnown (knownAt s.RIP)) :=
    FlagSet.union (FlagSet.zf rfl) (FlagSet.sf rfl)
  exact SiteOutput.ofAfter out (bits.project mask)

theorem atdfc (run : RegAluSteps) (p : Horizon r k t) : ExecutesSite r t 0xdfc :=
  arithmetic run p (bs := [0x49, 0x01, 0xC4]) (Ops.pinneddfc (σ := Slot.Mem) (by decide))
    (.add_r64_r64 0x49 0xc4 (by decide) (by decide))

theorem ate0d (run : RegLogicSteps) (p : Horizon r k t) : ExecutesSite r t 0xe0d :=
  logic run p (bs := [0x48, 0x85, 0xC0]) (Ops.pinnede0d (σ := Slot.Mem) (by decide))
    (fun _ _ => .test_r64_r64 0x48 0xc0 (by decide) (by decide))

theorem ate18 (run : RegAluSteps) (p : Horizon r k t) : ExecutesSite r t 0xe18 :=
  arithmetic run p (bs := [0x83, 0xF8, 0x03]) (Ops.pinnede18 (σ := Slot.Mem) (by decide))
    (.cmp_r32_imm8 0xf8 0x3 (by decide) (by decide))

theorem ate21 (run : RegLogicSteps) (p : Horizon r k t) : ExecutesSite r t 0xe21 :=
  logic run p (bs := [0xA9, 0xFB, 0xFF, 0xFF, 0xFF]) (Ops.pinnede21 (σ := Slot.Mem) (by decide))
    (fun _ _ => .test_eax_imm32 0xfffffffb)

theorem ate31 (run : RegLogicSteps) (p : Horizon r k t) : ExecutesSite r t 0xe31 :=
  logic run p (bs := [0x85, 0xC0]) (Ops.pinnede31 (σ := Slot.Mem) (by decide))
    (fun _ _ => .test_r32_r32 0xc0 (by decide))

theorem ate3e (run : RegAluSteps) (p : Horizon r k t) : ExecutesSite r t 0xe3e :=
  arithmetic run p (bs := [0x4C, 0x39, 0xE0]) (Ops.pinnede3e (σ := Slot.Mem) (by decide))
    (.cmp_r64_r64 0x4c 0xe0 (by decide) (by decide))

theorem ate56 (run : RegAluSteps) (p : Horizon r k t) : ExecutesSite r t 0xe56 :=
  arithmetic run p (bs := [0x4C, 0x39, 0xF8]) (Ops.pinnede56 (σ := Slot.Mem) (by decide))
    (.cmp_r64_r64 0x4c 0xf8 (by decide) (by decide))

theorem ate67 (run : RegLogicSteps) (p : Horizon r k t) : ExecutesSite r t 0xe67 :=
  logic run p (bs := [0x4D, 0x85, 0xFF]) (Ops.pinnede67 (σ := Slot.Mem) (by decide))
    (fun _ _ => .test_r64_r64 0x4d 0xff (by decide) (by decide))

theorem ate6c (run : RegLogicSteps) (p : Horizon r k t) : ExecutesSite r t 0xe6c :=
  logic run p (bs := [0x31, 0xD2]) (Ops.pinnede6c (σ := Slot.Mem) (by decide))
    (fun _ _ => .xor_r32_r32 0xd2 (by decide))

theorem ate83 (run : RegAluSteps) (p : Horizon r k t) : ExecutesSite r t 0xe83 :=
  arithmetic run p (bs := [0x48, 0xFF, 0xC2]) (Ops.pinnede83 (σ := Slot.Mem) (by decide))
    (.inc_r64 0x48 0xc2 (by decide) (by decide) (by decide))

theorem ate86 (run : RegAluSteps) (p : Horizon r k t) : ExecutesSite r t 0xe86 :=
  arithmetic run p (bs := [0x48, 0x39, 0xD3]) (Ops.pinnede86 (σ := Slot.Mem) (by decide))
    (.cmp_r64_r64 0x48 0xd3 (by decide) (by decide))

theorem ate8b (run : RegAluSteps) (p : Horizon r k t) : ExecutesSite r t 0xe8b :=
  arithmetic run p (bs := [0x01, 0xD9]) (Ops.pinnede8b (σ := Slot.Mem) (by decide))
    (.add_r32_r32 0xd9 (by decide))

theorem ate9a (run : RegAluSteps) (p : Horizon r k t) : ExecutesSite r t 0xe9a :=
  arithmetic run p (bs := [0x48, 0x29, 0xD9]) (Ops.pinnede9a (σ := Slot.Mem) (by decide))
    (.sub_r64_r64 0x48 0xd9 (by decide) (by decide))

theorem atea4 (run : RegAluSteps) (p : Horizon r k t) : ExecutesSite r t 0xea4 :=
  arithmetic run p (bs := [0x48, 0x05, 0xB3, 0x05, 0xFF, 0xFF]) (Ops.pinnedea4 (σ := Slot.Mem) (by decide))
    (.add_rax_imm32 0x48 0xffff05b3 (by decide))

theorem ateaa (run : RegAluSteps) (p : Horizon r k t) : ExecutesSite r t 0xeaa :=
  arithmetic run p (bs := [0x48, 0x3D, 0xB3, 0x05, 0x00, 0x00]) (Ops.pinnedeaa (σ := Slot.Mem) (by decide))
    (.cmp_rax_imm32 0x48 0x5b3 (by decide))

theorem ateb2 (run : RegAluSteps) (p : Horizon r k t) : ExecutesSite r t 0xeb2 :=
  arithmetic run p (bs := [0x48, 0x81, 0xC1, 0xFF, 0xFF, 0xFE, 0xFF]) (Ops.pinnedeb2 (σ := Slot.Mem) (by decide))
    (.add_r64_imm32 0x48 0xc1 0xfffeffff (by decide) (by decide) (by decide))

theorem ateb9 (run : RegAluSteps) (p : Horizon r k t) : ExecutesSite r t 0xeb9 :=
  arithmetic run p (bs := [0x48, 0x81, 0xF9, 0x4C, 0xFA, 0xFF, 0xFF]) (Ops.pinnedeb9 (σ := Slot.Mem) (by decide))
    (.cmp_r64_imm32 0x48 0xf9 0xfffffa4c (by decide) (by decide) (by decide))

theorem atecd (run : RegLogicSteps) (p : Horizon r k t) : ExecutesSite r t 0xecd :=
  logic run p (bs := [0x31, 0xD2]) (Ops.pinnedecd (σ := Slot.Mem) (by decide))
    (fun _ _ => .xor_r32_r32 0xd2 (by decide))

theorem atecf (run : RegLogicSteps) (p : Horizon r k t) : ExecutesSite r t 0xecf :=
  logic run p (bs := [0x31, 0xC9]) (Ops.pinnedecf (σ := Slot.Mem) (by decide))
    (fun _ _ => .xor_r32_r32 0xc9 (by decide))

theorem ated8 (run : RegLogicSteps) (p : Horizon r k t) : ExecutesSite r t 0xed8 :=
  logic run p (bs := [0x31, 0xDB]) (Ops.pinneded8 (σ := Slot.Mem) (by decide))
    (fun _ _ => .xor_r32_r32 0xdb (by decide))

theorem at1ebb3 (run : RegLogicSteps) (p : Horizon r k t) : ExecutesSite r t 0x1ebb3 :=
  logic run p (bs := [0x31, 0xF6]) (Ops.pinned1ebb3 (σ := Slot.Mem) (by decide))
    (fun _ _ => .xor_r32_r32 0xf6 (by decide))

theorem at1f278 (run : RegLogicSteps) (p : Horizon r k t) : ExecutesSite r t 0x1f278 :=
  logic run p (bs := [0x31, 0xF6]) (Ops.pinned1f278 (σ := Slot.Mem) (by decide))
    (fun _ _ => .xor_r32_r32 0xf6 (by decide))

theorem at260fe (run : RegLogicSteps) (p : Horizon r k t) : ExecutesSite r t 0x260fe :=
  logic run p (bs := [0x31, 0xF6]) (Ops.pinned260fe (σ := Slot.Mem) (by decide))
    (fun _ _ => .xor_r32_r32 0xf6 (by decide))

end JobChannel.HTTPS.Agent.ServiceElf.Transport.RecvSite
