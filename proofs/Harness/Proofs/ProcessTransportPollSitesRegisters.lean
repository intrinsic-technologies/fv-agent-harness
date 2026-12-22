import Harness.Proofs.ProcessTransportPollSitesMove
import Harness.Proofs.ServiceElfOpsSecure
import Harness.Proofs.ProcessTransportFormFlags
import Harness.Proofs.ProcessSlotRegMoveSpec
import Harness.Proofs.ProcessSlotRegLogicSpec
import Harness.Proofs.ProcessSlotRegAlu

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.PollSites
open _root_.Harness.Proofs.ProcessSlotTransport
open JobChannel.Startup JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3
variable {r : KernelRun} {k t i : Nat} {bs : List UInt8}

theorem move (step : RegMove.Transport) (p : Horizon r k t)
    (pin : Slice image i bs) (size : siteLength i = bs.length)
    (op : RegMove.Bytes bs) (flow : Enough (needed (pcAt i)) (liveOut i)) :
    ExecutesSite r t i := by
  apply pinned pin size
  intro j s u h
  have out := step op (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.mapped h.ready h.before.agree h.code h.step
  exact SiteOutput.ofAfter out (inherited h.ip flow)

theorem arithmetic (step : RegAluSteps) (p : Horizon r k t)
    (pin : Slice image i bs) (size : siteLength i = bs.length)
    {keep : Bool} (op : RegAlu bs keep)
    (flags : ∀ known, FlagSet (liveOut i) (regAluFlags keep known)) :
    ExecutesSite r t i := by
  apply pinned pin size
  intro j s u h
  have out := step (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u) op
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.mapped h.ready h.before.agree h.code h.step
  exact SiteOutput.ofAfter out (flags _)

theorem logical (step : RegLogicSteps) (p : Horizon r k t)
    (pin : Slice image i bs) (size : siteLength i = bs.length)
    (op : ∀ s : Slot.CPU, ∃ out, RegLogicEncoding (knownAt s.RIP) s bs out ∧
      FlagSet (liveOut i) out) : ExecutesSite r t i := by
  apply pinned pin size
  intro j s u h
  obtain ⟨next,encoding,flags⟩ := op s
  have out := step (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u) encoding
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.mapped h.ready h.before.agree h.code h.step
  exact SiteOutput.ofAfter out flags

theorem at76a (step : RegAluSteps) (p : Horizon r k t) : ExecutesSite r t 0x76a :=
  arithmetic (i := 0x76a) (bs := [0x48,0x83,0xec,0x18]) step p
    (Ops.pinned76a (σ := Slot.Mem) (by decide)) rfl
    (.sub_r64_imm8 0x48 0xec 0x18 (by decide) (by decide) (by decide))
    (fun _ => FlagSet.empty _)

theorem at773 (step : RegLogicSteps) (p : Horizon r k t) : ExecutesSite r t 0x773 :=
  logical (i := 0x773) (bs := [0x85,0xc0]) step p
    (Ops.pinned773 (σ := Slot.Mem) (by decide)) rfl
    (fun _ => ⟨_, (.test_r32_r32 0xc0 (by decide)),
      FlagSet.zf rfl⟩)

theorem at77b (step : RegLogicSteps) (p : Horizon r k t) : ExecutesSite r t 0x77b :=
  logical (i := 0x77b) (bs := [0x45,0x31,0xf6]) step p
    (Ops.pinned77b (σ := Slot.Mem) (by decide)) rfl
    (fun _ => ⟨_, (.xor_r32_r32_rex 0x45 0xf6 (by decide) (by decide)),
      FlagSet.empty _⟩)

theorem at77e (step : RegMove.Transport) (p : Horizon r k t) : ExecutesSite r t 0x77e :=
  move (i := 0x77e) (bs := [0x48,0x8d,0x1d,0x8b,0xf1,0x05,0x00]) step p
    (Ops.pinned77e (σ := Slot.Mem) (by decide)) rfl
    (.lea_r64 0x48 (by decide) 3 (.rip 0x5f18b) (by decide) (by decide) (by decide)) (by decide)

theorem at785 (step : RegMove.Transport) (p : Horizon r k t) : ExecutesSite r t 0x785 :=
  move (i := 0x785) (bs := [0xbf,0x23,0x00,0x00,0x00]) step p
    (Ops.pinned785 (σ := Slot.Mem) (by decide)) rfl
    (.mov_r32_imm32 0xbf (by decide) 0x23) (by decide)

theorem at78a (step : RegMove.Transport) (p : Horizon r k t) : ExecutesSite r t 0x78a :=
  move (i := 0x78a) (bs := [0xba,0x00,0x08,0x00,0x00]) step p
    (Ops.pinned78a (σ := Slot.Mem) (by decide)) rfl
    (.mov_r32_imm32 0xba (by decide) 0x800) (by decide)

theorem at797 (step : RegAluSteps) (p : Horizon r k t) : ExecutesSite r t 0x797 :=
  arithmetic (i := 0x797) (bs := [0x48,0x83,0xf8,0xf5]) step p
    (Ops.pinned797 (σ := Slot.Mem) (by decide)) rfl
    (.cmp_r64_imm8 0x48 0xf8 0xf5 (by decide) (by decide) (by decide))
    (fun _ => FlagSet.zf rfl)

theorem at7a1 (step : RegLogicSteps) (p : Horizon r k t) : ExecutesSite r t 0x7a1 :=
  logical (i := 0x7a1) (bs := [0x48,0x85,0xc0]) step p
    (Ops.pinned7a1 (σ := Slot.Mem) (by decide)) rfl
    (fun _ => ⟨_, (.test_r64_r64 0x48 0xc0 (by decide) (by decide)),
      FlagSet.union (FlagSet.zf rfl) (FlagSet.sf rfl)⟩)

theorem at7b7 (step : RegAluSteps) (p : Horizon r k t) : ExecutesSite r t 0x7b7 :=
  arithmetic (i := 0x7b7) (bs := [0x48,0x83,0xf8,0x36]) step p
    (Ops.pinned7b7 (σ := Slot.Mem) (by decide)) rfl
    (.cmp_r64_imm8 0x48 0xf8 0x36 (by decide) (by decide) (by decide))
    (fun _ => FlagSet.single (i := 0) rfl)

theorem at7c8 (step : RegLogicSteps) (p : Horizon r k t) : ExecutesSite r t 0x7c8 :=
  logical (i := 0x7c8) (bs := [0x66,0xc1,0xc1,0x08]) step p
    (Ops.pinned7c8 (σ := Slot.Mem) (by decide)) rfl
    (fun _ => ⟨_, (.rol_r16_imm8 0xc1 0x8 (by decide) (by decide)),
      FlagSet.empty _⟩)

theorem at7cc (step : RegMove.Transport) (p : Horizon r k t) : ExecutesSite r t 0x7cc :=
  move (i := 0x7cc) (bs := [0x0f,0xb7,0xc9]) step p
    (Ops.pinned7cc (σ := Slot.Mem) (by decide)) rfl
    (.movzx_r32_r16 0xc9 (by decide)) (by decide)

theorem at7cf (step : RegAluSteps) (p : Horizon r k t) : ExecutesSite r t 0x7cf :=
  arithmetic (i := 0x7cf) (bs := [0x81,0xf9,0x00,0x08,0x00,0x00]) step p
    (Ops.pinned7cf (σ := Slot.Mem) (by decide)) rfl
    (.cmp_r32_imm32 0xf9 0x800 (by decide) (by decide))
    (fun _ => FlagSet.zf rfl)

theorem at7e2 (step : RegMove.Transport) (p : Horizon r k t) : ExecutesSite r t 0x7e2 :=
  move (i := 0x7e2) (bs := [0x89,0xca]) step p
    (Ops.pinned7e2 (σ := Slot.Mem) (by decide)) rfl
    (.mov_r32_r32 0xca (by decide)) (by decide)

theorem at7e4 (step : RegLogicSteps) (p : Horizon r k t) : ExecutesSite r t 0x7e4 :=
  logical (i := 0x7e4) (bs := [0x80,0xe2,0xf0]) step p
    (Ops.pinned7e4 (σ := Slot.Mem) (by decide)) rfl
    (fun _ => ⟨_, (.and_r8_imm8 0xe2 0xf0 (by decide) (by decide) (by decide)),
      FlagSet.empty _⟩)

theorem at7e7 (step : RegAluSteps) (p : Horizon r k t) : ExecutesSite r t 0x7e7 :=
  arithmetic (i := 0x7e7) (bs := [0x80,0xfa,0x40]) step p
    (Ops.pinned7e7 (σ := Slot.Mem) (by decide)) rfl
    (.cmp_r8_imm8 0xfa 0x40 (by decide) (by decide) (by decide))
    (fun _ => FlagSet.zf rfl)

theorem at803 (step : RegLogicSteps) (p : Horizon r k t) : ExecutesSite r t 0x803 :=
  logical (i := 0x803) (bs := [0x0f,0xca]) step p
    (Ops.pinned803 (σ := Slot.Mem) (by decide)) rfl
    (fun _ => ⟨_, (.bswap_r32 0xca (by decide)),
      FlagSet.empty _⟩)

theorem at817 (step : RegLogicSteps) (p : Horizon r k t) : ExecutesSite r t 0x817 :=
  logical (i := 0x817) (bs := [0x0f,0xca]) step p
    (Ops.pinned817 (σ := Slot.Mem) (by decide)) rfl
    (fun _ => ⟨_, (.bswap_r32 0xca (by decide)),
      FlagSet.empty _⟩)

theorem at825 (step : RegLogicSteps) (p : Horizon r k t) : ExecutesSite r t 0x825 :=
  logical (i := 0x825) (bs := [0xc1,0xe1,0x02]) step p
    (Ops.pinned825 (σ := Slot.Mem) (by decide)) rfl
    (fun _ => ⟨_, (.shl_r32_imm8 0xe1 0x2 (by decide) (by decide)),
      FlagSet.empty _⟩)

theorem at828 (step : RegLogicSteps) (p : Horizon r k t) : ExecutesSite r t 0x828 :=
  logical (i := 0x828) (bs := [0x83,0xe1,0x3c]) step p
    (Ops.pinned828 (σ := Slot.Mem) (by decide)) rfl
    (fun _ => ⟨_, (.and_r32_imm8 0xe1 0x3c (by decide) (by decide)),
      FlagSet.empty _⟩)

theorem at82b (step : RegAluSteps) (p : Horizon r k t) : ExecutesSite r t 0x82b :=
  arithmetic (i := 0x82b) (bs := [0x80,0xf9,0x14]) step p
    (Ops.pinned82b (σ := Slot.Mem) (by decide)) rfl
    (.cmp_r8_imm8 0xf9 0x14 (by decide) (by decide) (by decide))
    (fun _ => FlagSet.single (i := 0) rfl)

theorem at83b (step : RegLogicSteps) (p : Horizon r k t) : ExecutesSite r t 0x83b :=
  logical (i := 0x83b) (bs := [0x66,0xc1,0xc2,0x08]) step p
    (Ops.pinned83b (σ := Slot.Mem) (by decide)) rfl
    (fun _ => ⟨_, (.rol_r16_imm8 0xc2 0x8 (by decide) (by decide)),
      FlagSet.empty _⟩)

theorem at83f (step : RegMove.Transport) (p : Horizon r k t) : ExecutesSite r t 0x83f :=
  move (i := 0x83f) (bs := [0x44,0x0f,0xb7,0xe2]) step p
    (Ops.pinned83f (σ := Slot.Mem) (by decide)) rfl
    (.movzx_r32_r16_rex 0x44 (by decide) 0xe2 (by decide)) (by decide)

theorem at843 (step : RegMove.Transport) (p : Horizon r k t) : ExecutesSite r t 0x843 :=
  move (i := 0x843) (bs := [0x49,0x8d,0x54,0x24,0x0e]) step p
    (Ops.pinned843 (σ := Slot.Mem) (by decide)) rfl
    (.lea_r64 0x49 (by decide) 2 (.sib 12 none 0 (.d8 0xe)) (by decide) (by decide) (by decide)) (by decide)

theorem at848 (step : RegAluSteps) (p : Horizon r k t) : ExecutesSite r t 0x848 :=
  arithmetic (i := 0x848) (bs := [0x48,0x39,0xc2]) step p
    (Ops.pinned848 (σ := Slot.Mem) (by decide)) rfl
    (.cmp_r64_r64 0x48 0xc2 (by decide) (by decide))
    (fun _ => FlagSet.cfZf rfl rfl)

theorem at851 (step : RegMove.Transport) (p : Horizon r k t) : ExecutesSite r t 0x851 :=
  move (i := 0x851) (bs := [0x48,0x8d,0x41,0x14]) step p
    (Ops.pinned851 (σ := Slot.Mem) (by decide)) rfl
    (.lea_r64 0x48 (by decide) 0 (.base 1 (.d8 0x14)) (by decide) (by decide) (by decide)) (by decide)

theorem at855 (step : RegAluSteps) (p : Horizon r k t) : ExecutesSite r t 0x855 :=
  arithmetic (i := 0x855) (bs := [0x4c,0x39,0xe0]) step p
    (Ops.pinned855 (σ := Slot.Mem) (by decide)) rfl
    (.cmp_r64_r64 0x4c 0xe0 (by decide) (by decide))
    (fun _ => FlagSet.cfZf rfl rfl)

theorem at863 (step : RegLogicSteps) (p : Horizon r k t) : ExecutesSite r t 0x863 :=
  logical (i := 0x863) (bs := [0x66,0xc1,0xc0,0x08]) step p
    (Ops.pinned863 (σ := Slot.Mem) (by decide)) rfl
    (fun _ => ⟨_, (.rol_r16_imm8 0xc0 0x8 (by decide) (by decide)),
      FlagSet.empty _⟩)

theorem at874 (step : RegMove.Transport) (p : Horizon r k t) : ExecutesSite r t 0x874 :=
  move (i := 0x874) (bs := [0x48,0x8d,0x34,0x19]) step p
    (Ops.pinned874 (σ := Slot.Mem) (by decide)) rfl
    (.lea_r64 0x48 (by decide) 6 (.sib 1 (some 3) 0 .none) (by decide) (by decide) (by decide)) (by decide)

theorem at878 (step : RegAluSteps) (p : Horizon r k t) : ExecutesSite r t 0x878 :=
  arithmetic (i := 0x878) (bs := [0x48,0x83,0xc6,0x0e]) step p
    (Ops.pinned878 (σ := Slot.Mem) (by decide)) rfl
    (.add_r64_imm8 0x48 0xc6 0xe (by decide) (by decide) (by decide))
    (fun _ => FlagSet.empty _)

theorem at880 (step : RegLogicSteps) (p : Horizon r k t) : ExecutesSite r t 0x880 :=
  logical (i := 0x880) (bs := [0x66,0xc1,0xc0,0x08]) step p
    (Ops.pinned880 (σ := Slot.Mem) (by decide)) rfl
    (fun _ => ⟨_, (.rol_r16_imm8 0xc0 0x8 (by decide) (by decide)),
      FlagSet.empty _⟩)

theorem at897 (step : RegLogicSteps) (p : Horizon r k t) : ExecutesSite r t 0x897 :=
  logical (i := 0x897) (bs := [0x41,0xc1,0xed,0x02]) step p
    (Ops.pinned897 (σ := Slot.Mem) (by decide)) rfl
    (fun _ => ⟨_, (.shr_r32_imm8_rex 0x41 0xed 0x2 (by decide) (by decide) (by decide)),
      FlagSet.empty _⟩)

theorem at89b (step : RegLogicSteps) (p : Horizon r k t) : ExecutesSite r t 0x89b :=
  logical (i := 0x89b) (bs := [0x41,0x83,0xe5,0xfc]) step p
    (Ops.pinned89b (σ := Slot.Mem) (by decide)) rfl
    (fun _ => ⟨_, (.and_r32_imm8_rex 0x41 0xe5 0xfc (by decide) (by decide) (by decide)),
      FlagSet.empty _⟩)

theorem at89f (step : RegAluSteps) (p : Horizon r k t) : ExecutesSite r t 0x89f :=
  arithmetic (i := 0x89f) (bs := [0x41,0x80,0xfd,0x14]) step p
    (Ops.pinned89f (σ := Slot.Mem) (by decide)) rfl
    (.cmp_r8_imm8_rex 0x41 0xfd 0x14 (by decide) (by decide) (by decide))
    (fun _ => FlagSet.single (i := 0) rfl)

theorem at8a9 (step : RegAluSteps) (p : Horizon r k t) : ExecutesSite r t 0x8a9 :=
  arithmetic (i := 0x8a9) (bs := [0x49,0x29,0xcc]) step p
    (Ops.pinned8a9 (σ := Slot.Mem) (by decide)) rfl
    (.sub_r64_r64 0x49 0xcc (by decide) (by decide))
    (fun _ => FlagSet.empty _)

theorem at8af (step : RegAluSteps) (p : Horizon r k t) : ExecutesSite r t 0x8af :=
  arithmetic (i := 0x8af) (bs := [0x4d,0x29,0xef]) step p
    (Ops.pinned8af (σ := Slot.Mem) (by decide)) rfl
    (.sub_r64_r64 0x4d 0xef (by decide) (by decide))
    (fun _ => FlagSet.single (i := 0) rfl)

theorem at8bc (step : RegLogicSteps) (p : Horizon r k t) : ExecutesSite r t 0x8bc :=
  logical (i := 0x8bc) (bs := [0xf6,0xc1,0x04]) step p
    (Ops.pinned8bc (σ := Slot.Mem) (by decide)) rfl
    (fun _ => ⟨_, (.test_r8_imm8_low 0xc1 0x4 (by decide) (by decide) (by decide)),
      FlagSet.zf rfl⟩)

theorem at8cc (step : RegLogicSteps) (p : Horizon r k t) : ExecutesSite r t 0x8cc :=
  logical (i := 0x8cc) (bs := [0x41,0x0f,0xc8]) step p
    (Ops.pinned8cc (σ := Slot.Mem) (by decide)) rfl
    (fun _ => ⟨_, (.bswap_r32_rex 0x41 (by decide) 0xc8 (by decide)),
      FlagSet.empty _⟩)

theorem at8cf (step : RegLogicSteps) (p : Horizon r k t) : ExecutesSite r t 0x8cf :=
  logical (i := 0x8cf) (bs := [0x0f,0xcf]) step p
    (Ops.pinned8cf (σ := Slot.Mem) (by decide)) rfl
    (fun _ => ⟨_, (.bswap_r32 0xcf (by decide)),
      FlagSet.empty _⟩)

theorem at8de (step : RegLogicSteps) (p : Horizon r k t) : ExecutesSite r t 0x8de :=
  logical (i := 0x8de) (bs := [0xf7,0xd1]) step p
    (Ops.pinned8de (σ := Slot.Mem) (by decide)) rfl
    (fun _ => ⟨_, (.not_r32 0xd1 (by decide) (by decide)),
      FlagSet.empty _⟩)

theorem at8e0 (step : RegLogicSteps) (p : Horizon r k t) : ExecutesSite r t 0x8e0 :=
  logical (i := 0x8e0) (bs := [0xf6,0xc1,0x12]) step p
    (Ops.pinned8e0 (σ := Slot.Mem) (by decide)) rfl
    (fun _ => ⟨_, (.test_r8_imm8_low 0xc1 0x12 (by decide) (by decide) (by decide)),
      FlagSet.zf rfl⟩)

theorem at8ef (step : RegAluSteps) (p : Horizon r k t) : ExecutesSite r t 0x8ef :=
  arithmetic (i := 0x8ef) (bs := [0xff,0xc0]) step p
    (Ops.pinned8ef (σ := Slot.Mem) (by decide)) rfl
    (.inc_r32 0xc0 (by decide) (by decide))
    (fun _ => FlagSet.empty _)

theorem at8f1 (step : RegAluSteps) (p : Horizon r k t) : ExecutesSite r t 0x8f1 :=
  arithmetic (i := 0x8f1) (bs := [0x39,0xc7]) step p
    (Ops.pinned8f1 (σ := Slot.Mem) (by decide)) rfl
    (.cmp_r32_r32 0xc7 (by decide))
    (fun _ => FlagSet.zf rfl)

theorem at8f9 (step : RegAluSteps) (p : Horizon r k t) : ExecutesSite r t 0x8f9 :=
  arithmetic (i := 0x8f9) (bs := [0x41,0x80,0xfd,0x18]) step p
    (Ops.pinned8f9 (σ := Slot.Mem) (by decide)) rfl
    (.cmp_r8_imm8_rex 0x41 0xfd 0x18 (by decide) (by decide) (by decide))
    (fun _ => FlagSet.single (i := 0) rfl)

theorem at8ff (step : RegMove.Transport) (p : Horizon r k t) : ExecutesSite r t 0x8ff :=
  move (i := 0x8ff) (bs := [0xb8,0x14,0x00,0x00,0x00]) step p
    (Ops.pinned8ff (σ := Slot.Mem) (by decide)) rfl
    (.mov_r32_imm32 0xb8 (by decide) 0x14) (by decide)

theorem at908 (step : RegAluSteps) (p : Horizon r k t) : ExecutesSite r t 0x908 :=
  arithmetic (i := 0x908) (bs := [0x83,0xf9,0x01]) step p
    (Ops.pinned908 (σ := Slot.Mem) (by decide)) rfl
    (.cmp_r32_imm8 0xf9 0x1 (by decide) (by decide))
    (fun _ => FlagSet.zf rfl)

theorem at90d (step : RegAluSteps) (p : Horizon r k t) : ExecutesSite r t 0x90d :=
  arithmetic (i := 0x90d) (bs := [0x83,0xf9,0x02]) step p
    (Ops.pinned90d (σ := Slot.Mem) (by decide)) rfl
    (.cmp_r32_imm8 0xf9 0x2 (by decide) (by decide))
    (fun _ => FlagSet.zf rfl)

theorem at912 (step : RegLogicSteps) (p : Horizon r k t) : ExecutesSite r t 0x912 :=
  logical (i := 0x912) (bs := [0x85,0xc9]) step p
    (Ops.pinned912 (σ := Slot.Mem) (by decide)) rfl
    (fun _ => ⟨_, (.test_r32_r32 0xc9 (by decide)),
      FlagSet.zf rfl⟩)

theorem at920 (step : RegAluSteps) (p : Horizon r k t) : ExecutesSite r t 0x920 :=
  arithmetic (i := 0x920) (bs := [0x80,0xf9,0x04]) step p
    (Ops.pinned920 (σ := Slot.Mem) (by decide)) rfl
    (.cmp_r8_imm8 0xf9 0x4 (by decide) (by decide) (by decide))
    (fun _ => FlagSet.zf rfl)

theorem at92a (step : RegLogicSteps) (p : Horizon r k t) : ExecutesSite r t 0x92a :=
  logical (i := 0x92a) (bs := [0x66,0xc1,0xc1,0x08]) step p
    (Ops.pinned92a (σ := Slot.Mem) (by decide)) rfl
    (fun _ => ⟨_, (.rol_r16_imm8 0xc1 0x8 (by decide) (by decide)),
      FlagSet.empty _⟩)

theorem at935 (step : RegMove.Transport) (p : Horizon r k t) : ExecutesSite r t 0x935 :=
  move (i := 0x935) (bs := [0xb1,0x04]) step p
    (Ops.pinned935 (σ := Slot.Mem) (by decide)) rfl
    (.mov_r8_imm8 0xb1 (by decide) 0x4) (by decide)

theorem at939 (step : RegAluSteps) (p : Horizon r k t) : ExecutesSite r t 0x939 :=
  arithmetic (i := 0x939) (bs := [0x80,0xf9,0x02]) step p
    (Ops.pinned939 (σ := Slot.Mem) (by decide)) rfl
    (.cmp_r8_imm8 0xf9 0x2 (by decide) (by decide) (by decide))
    (fun _ => FlagSet.single (i := 0) rfl)

theorem at93e (step : RegMove.Transport) (p : Horizon r k t) : ExecutesSite r t 0x93e :=
  move (i := 0x93e) (bs := [0x0f,0xb6,0xc9]) step p
    (Ops.pinned93e (σ := Slot.Mem) (by decide)) rfl
    (.movzx_r32_r8 0xc9 (by decide) (by decide)) (by decide)

theorem at941 (step : RegMove.Transport) (p : Horizon r k t) : ExecutesSite r t 0x941 :=
  move (i := 0x941) (bs := [0x48,0x8d,0x14,0x08]) step p
    (Ops.pinned941 (σ := Slot.Mem) (by decide)) rfl
    (.lea_r64 0x48 (by decide) 2 (.sib 0 (some 1) 0 .none) (by decide) (by decide) (by decide)) (by decide)

theorem at945 (step : RegAluSteps) (p : Horizon r k t) : ExecutesSite r t 0x945 :=
  arithmetic (i := 0x945) (bs := [0x48,0x83,0xc2,0x04]) step p
    (Ops.pinned945 (σ := Slot.Mem) (by decide)) rfl
    (.add_r64_imm8 0x48 0xc2 0x4 (by decide) (by decide) (by decide))
    (fun _ => FlagSet.empty _)

theorem at949 (step : RegAluSteps) (p : Horizon r k t) : ExecutesSite r t 0x949 :=
  arithmetic (i := 0x949) (bs := [0x48,0x01,0xc8]) step p
    (Ops.pinned949 (σ := Slot.Mem) (by decide)) rfl
    (.add_r64_r64 0x48 0xc8 (by decide) (by decide))
    (fun _ => FlagSet.empty _)

theorem at94c (step : RegAluSteps) (p : Horizon r k t) : ExecutesSite r t 0x94c :=
  arithmetic (i := 0x94c) (bs := [0x4c,0x39,0xea]) step p
    (Ops.pinned94c (σ := Slot.Mem) (by decide)) rfl
    (.cmp_r64_r64 0x4c 0xea (by decide) (by decide))
    (fun _ => FlagSet.cfZf rfl rfl)

theorem at958 (step : RegLogicSteps) (p : Horizon r k t) : ExecutesSite r t 0x958 :=
  logical (i := 0x958) (bs := [0x66,0x85,0xc0]) step p
    (Ops.pinned958 (σ := Slot.Mem) (by decide)) rfl
    (fun _ => ⟨_, (.test_r16_r16 0xc0 (by decide)),
      FlagSet.zf rfl⟩)

theorem at961 (step : RegMove.Transport) (p : Horizon r k t) : ExecutesSite r t 0x961 :=
  move (i := 0x961) (bs := [0x0f,0xb7,0xc0]) step p
    (Ops.pinned961 (σ := Slot.Mem) (by decide)) rfl
    (.movzx_r32_r16 0xc0 (by decide)) (by decide)

theorem at964 (step : RegAluSteps) (p : Horizon r k t) : ExecutesSite r t 0x964 :=
  arithmetic (i := 0x964) (bs := [0x3d,0xb5,0x05,0x00,0x00]) step p
    (Ops.pinned964 (σ := Slot.Mem) (by decide)) rfl
    (.cmp_eax_imm32 0x5b5)
    (fun _ => FlagSet.single (i := 0) rfl)

theorem at974 (step : RegAluSteps) (p : Horizon r k t) : ExecutesSite r t 0x974 :=
  arithmetic (i := 0x974) (bs := [0x41,0xff,0xc0]) step p
    (Ops.pinned974 (σ := Slot.Mem) (by decide)) rfl
    (.inc_r32_rex 0x41 0xc0 (by decide) (by decide) (by decide))
    (fun _ => FlagSet.empty _)

theorem at988 (step : RegLogicSteps) (p : Horizon r k t) : ExecutesSite r t 0x988 :=
  logical (i := 0x988) (bs := [0x66,0xc1,0xc0,0x08]) step p
    (Ops.pinned988 (σ := Slot.Mem) (by decide)) rfl
    (fun _ => ⟨_, (.rol_r16_imm8 0xc0 0x8 (by decide) (by decide)),
      FlagSet.empty _⟩)

theorem at992 (step : RegMove.Transport) (p : Horizon r k t) : ExecutesSite r t 0x992 :=
  move (i := 0x992) (bs := [0x0f,0xb7,0xc0]) step p
    (Ops.pinned992 (σ := Slot.Mem) (by decide)) rfl
    (.movzx_r32_r16 0xc0 (by decide)) (by decide)

theorem at9b1 (step : RegAluSteps) (p : Horizon r k t) : ExecutesSite r t 0x9b1 :=
  arithmetic (i := 0x9b1) (bs := [0x41,0xff,0xc6]) step p
    (Ops.pinned9b1 (σ := Slot.Mem) (by decide)) rfl
    (.inc_r32_rex 0x41 0xc6 (by decide) (by decide) (by decide))
    (fun _ => FlagSet.empty _)

theorem at9b4 (step : RegAluSteps) (p : Horizon r k t) : ExecutesSite r t 0x9b4 :=
  arithmetic (i := 0x9b4) (bs := [0x41,0x83,0xfe,0x40]) step p
    (Ops.pinned9b4 (σ := Slot.Mem) (by decide)) rfl
    (.cmp_r32_imm8_rex 0x41 0xfe 0x40 (by decide) (by decide) (by decide))
    (fun _ => FlagSet.zf rfl)

theorem at9c3 (step : RegLogicSteps) (p : Horizon r k t) : ExecutesSite r t 0x9c3 :=
  logical (i := 0x9c3) (bs := [0xf6,0xc1,0x10]) step p
    (Ops.pinned9c3 (σ := Slot.Mem) (by decide)) rfl
    (fun _ => ⟨_, (.test_r8_imm8_low 0xc1 0x10 (by decide) (by decide) (by decide)),
      FlagSet.zf rfl⟩)

theorem at9cc (step : RegLogicSteps) (p : Horizon r k t) : ExecutesSite r t 0x9cc :=
  logical (i := 0x9cc) (bs := [0x66,0xc1,0xc0,0x08]) step p
    (Ops.pinned9cc (σ := Slot.Mem) (by decide)) rfl
    (fun _ => ⟨_, (.rol_r16_imm8 0xc0 0x8 (by decide) (by decide)),
      FlagSet.empty _⟩)

theorem at9d0 (step : RegMove.Transport) (p : Horizon r k t) : ExecutesSite r t 0x9d0 :=
  move (i := 0x9d0) (bs := [0x0f,0xb7,0xc0]) step p
    (Ops.pinned9d0 (σ := Slot.Mem) (by decide)) rfl
    (.movzx_r32_r16 0xc0 (by decide)) (by decide)

theorem at9f4 (step : RegAluSteps) (p : Horizon r k t) : ExecutesSite r t 0x9f4 :=
  arithmetic (i := 0x9f4) (bs := [0x4d,0x39,0xec]) step p
    (Ops.pinned9f4 (σ := Slot.Mem) (by decide)) rfl
    (.cmp_r64_r64 0x4d 0xec (by decide) (by decide))
    (fun _ => FlagSet.zf rfl)

theorem at9f9 (step : RegLogicSteps) (p : Horizon r k t) : ExecutesSite r t 0x9f9 :=
  logical (i := 0x9f9) (bs := [0x83,0xe0,0x01]) step p
    (Ops.pinned9f9 (σ := Slot.Mem) (by decide)) rfl
    (fun _ => ⟨_, (.and_r32_imm8 0xe0 0x1 (by decide) (by decide)),
      FlagSet.zf rfl⟩)

theorem ata12 (step : RegMove.Transport) (p : Horizon r k t) : ExecutesSite r t 0xa12 :=
  move (i := 0xa12) (bs := [0xb8,0x00,0x00,0x01,0x00]) step p
    (Ops.pinneda12 (σ := Slot.Mem) (by decide)) rfl
    (.mov_r32_imm32 0xb8 (by decide) 0x10000) (by decide)

theorem ata17 (step : RegAluSteps) (p : Horizon r k t) : ExecutesSite r t 0xa17 :=
  arithmetic (i := 0xa17) (bs := [0x48,0x29,0xc8]) step p
    (Ops.pinneda17 (σ := Slot.Mem) (by decide)) rfl
    (.sub_r64_r64 0x48 0xc8 (by decide) (by decide))
    (fun _ => FlagSet.empty _)

theorem ata1a (step : RegAluSteps) (p : Horizon r k t) : ExecutesSite r t 0xa1a :=
  arithmetic (i := 0xa1a) (bs := [0x49,0x39,0xc7]) step p
    (Ops.pinneda1a (σ := Slot.Mem) (by decide)) rfl
    (.cmp_r64_r64 0x49 0xc7 (by decide) (by decide))
    (fun _ => FlagSet.single (i := 0) rfl)

theorem ata21 (step : RegLogicSteps) (p : Horizon r k t) : ExecutesSite r t 0xa21 :=
  logical (i := 0xa21) (bs := [0x48,0x85,0xc0]) step p
    (Ops.pinneda21 (σ := Slot.Mem) (by decide)) rfl
    (fun _ => ⟨_, (.test_r64_r64 0x48 0xc0 (by decide) (by decide)),
      FlagSet.zf rfl⟩)

theorem ata24 (step : RegMove.Transport) (p : Horizon r k t) : ExecutesSite r t 0xa24 :=
  move (i := 0xa24) (bs := [0x4c,0x8d,0x0d,0xf5,0xe8,0x04,0x00]) step p
    (Ops.pinneda24 (σ := Slot.Mem) (by decide)) rfl
    (.lea_r64 0x4c (by decide) 1 (.rip 0x4e8f5) (by decide) (by decide) (by decide)) (by decide)

theorem ata2d (step : RegAluSteps) (p : Horizon r k t) : ExecutesSite r t 0xa2d :=
  arithmetic (i := 0xa2d) (bs := [0x4d,0x01,0xea]) step p
    (Ops.pinneda2d (σ := Slot.Mem) (by decide)) rfl
    (.add_r64_r64 0x4d 0xea (by decide) (by decide))
    (fun _ => FlagSet.empty _)

theorem ata37 (step : RegAluSteps) (p : Horizon r k t) : ExecutesSite r t 0xa37 :=
  arithmetic (i := 0xa37) (bs := [0x48,0x01,0xca]) step p
    (Ops.pinneda37 (σ := Slot.Mem) (by decide)) rfl
    (.add_r64_r64 0x48 0xca (by decide) (by decide))
    (fun _ => FlagSet.empty _)

theorem ata3a (step : RegLogicSteps) (p : Horizon r k t) : ExecutesSite r t 0xa3a :=
  logical (i := 0xa3a) (bs := [0x31,0xf6]) step p
    (Ops.pinneda3a (σ := Slot.Mem) (by decide)) rfl
    (fun _ => ⟨_, (.xor_r32_r32 0xf6 (by decide)),
      FlagSet.empty _⟩)

theorem ata40 (step : RegMove.Transport) (p : Horizon r k t) : ExecutesSite r t 0xa40 :=
  move (i := 0xa40) (bs := [0x44,0x8d,0x04,0x32]) step p
    (Ops.pinneda40 (σ := Slot.Mem) (by decide)) rfl
    (.lea_r32_rex 0x44 (by decide) 0 (.sib 2 (some 6) 0 .none) (by decide) (by decide) (by decide)) (by decide)

theorem ata44 (step : RegMove.Transport) (p : Horizon r k t) : ExecutesSite r t 0xa44 :=
  move (i := 0xa44) (bs := [0x45,0x0f,0xb7,0xc0]) step p
    (Ops.pinneda44 (σ := Slot.Mem) (by decide)) rfl
    (.movzx_r32_r16_rex 0x45 (by decide) 0xc0 (by decide)) (by decide)

theorem ata4c (step : RegAluSteps) (p : Horizon r k t) : ExecutesSite r t 0xa4c :=
  arithmetic (i := 0xa4c) (bs := [0x48,0xff,0xc6]) step p
    (Ops.pinneda4c (σ := Slot.Mem) (by decide)) rfl
    (.inc_r64 0x48 0xc6 (by decide) (by decide) (by decide))
    (fun _ => FlagSet.empty _)

theorem ata4f (step : RegAluSteps) (p : Horizon r k t) : ExecutesSite r t 0xa4f :=
  arithmetic (i := 0xa4f) (bs := [0x48,0x39,0xf0]) step p
    (Ops.pinneda4f (σ := Slot.Mem) (by decide)) rfl
    (.cmp_r64_r64 0x48 0xf0 (by decide) (by decide))
    (fun _ => FlagSet.zf rfl)

theorem ata54 (step : RegAluSteps) (p : Horizon r k t) : ExecutesSite r t 0xa54 :=
  arithmetic (i := 0xa54) (bs := [0x48,0x01,0xc1]) step p
    (Ops.pinneda54 (σ := Slot.Mem) (by decide)) rfl
    (.add_r64_r64 0x48 0xc1 (by decide) (by decide))
    (fun _ => FlagSet.empty _)

theorem ata5e (step : RegAluSteps) (p : Horizon r k t) : ExecutesSite r t 0xa5e :=
  arithmetic (i := 0xa5e) (bs := [0x41,0x01,0xc3]) step p
    (Ops.pinneda5e (σ := Slot.Mem) (by decide)) rfl
    (.add_r32_r32_rex 0x41 0xc3 (by decide) (by decide))
    (fun _ => FlagSet.empty _)

theorem ata7e (step : RegAluSteps) (p : Horizon r k t) : ExecutesSite r t 0xa7e :=
  arithmetic (i := 0xa7e) (bs := [0x41,0xff,0xc3]) step p
    (Ops.pinneda7e (σ := Slot.Mem) (by decide)) rfl
    (.inc_r32_rex 0x41 0xc3 (by decide) (by decide) (by decide))
    (fun _ => FlagSet.empty _)

theorem ataa1 (step : RegMove.Transport) (p : Horizon r k t) : ExecutesSite r t 0xaa1 :=
  move (i := 0xaa1) (bs := [0xbe,0x10,0x00,0x00,0x00]) step p
    (Ops.pinnedaa1 (σ := Slot.Mem) (by decide)) rfl
    (.mov_r32_imm32 0xbe (by decide) 0x10) (by decide)

theorem ataa6 (step : RegLogicSteps) (p : Horizon r k t) : ExecutesSite r t 0xaa6 :=
  logical (i := 0xaa6) (bs := [0x31,0xd2]) step p
    (Ops.pinnedaa6 (σ := Slot.Mem) (by decide)) rfl
    (fun _ => ⟨_, (.xor_r32_r32 0xd2 (by decide)),
      FlagSet.empty _⟩)

theorem ataa8 (step : RegLogicSteps) (p : Horizon r k t) : ExecutesSite r t 0xaa8 :=
  logical (i := 0xaa8) (bs := [0x31,0xc9]) step p
    (Ops.pinnedaa8 (σ := Slot.Mem) (by decide)) rfl
    (fun _ => ⟨_, (.xor_r32_r32 0xc9 (by decide)),
      FlagSet.empty _⟩)

theorem ataaf (step : RegLogicSteps) (p : Horizon r k t) : ExecutesSite r t 0xaaf :=
  logical (i := 0xaaf) (bs := [0x85,0xc0]) step p
    (Ops.pinnedaaf (σ := Slot.Mem) (by decide)) rfl
    (fun _ => ⟨_, (.test_r32_r32 0xc0 (by decide)),
      FlagSet.sf rfl⟩)

theorem atae3 (step : RegMove.Transport) (p : Horizon r k t) : ExecutesSite r t 0xae3 :=
  move (i := 0xae3) (bs := [0x8d,0x48,0x01]) step p
    (Ops.pinnedae3 (σ := Slot.Mem) (by decide)) rfl
    (.lea_r32 1 (.base 0 (.d8 0x1)) (by decide) (by decide) (by decide)) (by decide)

theorem ataec (step : RegAluSteps) (p : Horizon r k t) : ExecutesSite r t 0xaec :=
  arithmetic (i := 0xaec) (bs := [0x83,0xf8,0x0c]) step p
    (Ops.pinnedaec (σ := Slot.Mem) (by decide)) rfl
    (.cmp_r32_imm8 0xf8 0xc (by decide) (by decide))
    (fun _ => FlagSet.union (FlagSet.sf rfl) (FlagSet.single (i := 11) rfl))

theorem ataf1 (step : RegMove.Transport) (p : Horizon r k t) : ExecutesSite r t 0xaf1 :=
  move (i := 0xaf1) (bs := [0x48,0x8d,0x05,0x3e,0x6b,0x02,0x00]) step p
    (Ops.pinnedaf1 (σ := Slot.Mem) (by decide)) rfl
    (.lea_r64 0x48 (by decide) 0 (.rip 0x26b3e) (by decide) (by decide) (by decide)) (by decide)

theorem atafa (step : RegMove.Transport) (p : Horizon r k t) : ExecutesSite r t 0xafa :=
  move (i := 0xafa) (bs := [0x48,0x8d,0x05,0xb3,0x69,0x02,0x00]) step p
    (Ops.pinnedafa (σ := Slot.Mem) (by decide)) rfl
    (.lea_r64 0x48 (by decide) 0 (.rip 0x269b3) (by decide) (by decide) (by decide)) (by decide)

theorem atb03 (step : RegMove.Transport) (p : Horizon r k t) : ExecutesSite r t 0xb03 :=
  move (i := 0xb03) (bs := [0x48,0x8d,0x05,0xc5,0x6c,0x02,0x00]) step p
    (Ops.pinnedb03 (σ := Slot.Mem) (by decide)) rfl
    (.lea_r64 0x48 (by decide) 0 (.rip 0x26cc5) (by decide) (by decide) (by decide)) (by decide)

theorem atb1b (step : RegMove.Transport) (p : Horizon r k t) : ExecutesSite r t 0xb1b :=
  move (i := 0xb1b) (bs := [0xb8,0xff,0xff,0xff,0xff]) step p
    (Ops.pinnedb1b (σ := Slot.Mem) (by decide)) rfl
    (.mov_r32_imm32 0xb8 (by decide) 0xffffffff) (by decide)

theorem atb20 (step : RegAluSteps) (p : Horizon r k t) : ExecutesSite r t 0xb20 :=
  arithmetic (i := 0xb20) (bs := [0x48,0x83,0xc4,0x18]) step p
    (Ops.pinnedb20 (σ := Slot.Mem) (by decide)) rfl
    (.add_r64_imm8 0x48 0xc4 0x18 (by decide) (by decide) (by decide))
    (fun _ => FlagSet.empty _)

theorem atb49 (step : RegAluSteps) (p : Horizon r k t) : ExecutesSite r t 0xb49 :=
  arithmetic (i := 0xb49) (bs := [0x48,0x01,0xc0]) step p
    (Ops.pinnedb49 (σ := Slot.Mem) (by decide)) rfl
    (.add_r64_r64 0x48 0xc0 (by decide) (by decide))
    (fun _ => FlagSet.empty _)

theorem atb4c (step : RegMove.Transport) (p : Horizon r k t) : ExecutesSite r t 0xb4c :=
  move (i := 0xb4c) (bs := [0xb9,0x00,0x28,0x6b,0xee]) step p
    (Ops.pinnedb4c (σ := Slot.Mem) (by decide)) rfl
    (.mov_r32_imm32 0xb9 (by decide) 0xee6b2800) (by decide)

theorem atb51 (step : RegAluSteps) (p : Horizon r k t) : ExecutesSite r t 0xb51 :=
  arithmetic (i := 0xb51) (bs := [0x48,0x39,0xc8]) step p
    (Ops.pinnedb51 (σ := Slot.Mem) (by decide)) rfl
    (.cmp_r64_r64 0x48 0xc8 (by decide) (by decide))
    (fun _ => FlagSet.single (i := 0) rfl)

theorem atb77 (step : RegLogicSteps) (p : Horizon r k t) : ExecutesSite r t 0xb77 :=
  logical (i := 0xb77) (bs := [0x85,0xc0]) step p
    (Ops.pinnedb77 (σ := Slot.Mem) (by decide)) rfl
    (fun _ => ⟨_, (.test_r32_r32 0xc0 (by decide)),
      FlagSet.sf rfl⟩)

theorem atb7b (step : RegAluSteps) (p : Horizon r k t) : ExecutesSite r t 0xb7b :=
  arithmetic (i := 0xb7b) (bs := [0x48,0x83,0xc4,0x18]) step p
    (Ops.pinnedb7b (σ := Slot.Mem) (by decide)) rfl
    (.add_r64_imm8 0x48 0xc4 0x18 (by decide) (by decide) (by decide))
    (fun _ => FlagSet.empty _)

theorem atb8e (step : RegMove.Transport) (p : Horizon r k t) : ExecutesSite r t 0xb8e :=
  move (i := 0xb8e) (bs := [0x48,0x8d,0x05,0xac,0x64,0x02,0x00]) step p
    (Ops.pinnedb8e (σ := Slot.Mem) (by decide)) rfl
    (.lea_r64 0x48 (by decide) 0 (.rip 0x264ac) (by decide) (by decide) (by decide)) (by decide)

theorem atb9a (step : RegMove.Transport) (p : Horizon r k t) : ExecutesSite r t 0xb9a :=
  move (i := 0xb9a) (bs := [0x48,0x8d,0x05,0xcd,0x69,0x02,0x00]) step p
    (Ops.pinnedb9a (σ := Slot.Mem) (by decide)) rfl
    (.lea_r64 0x48 (by decide) 0 (.rip 0x269cd) (by decide) (by decide) (by decide)) (by decide)

theorem at12b3 (step : RegLogicSteps) (p : Horizon r k t) : ExecutesSite r t 0x12b3 :=
  logical (i := 0x12b3) (bs := [0x48,0x85,0xc0]) step p
    (Ops.pinned12b3 (σ := Slot.Mem) (by decide)) rfl
    (fun _ => ⟨_, (.test_r64_r64 0x48 0xc0 (by decide) (by decide)),
      FlagSet.zf rfl⟩)

theorem at12cd (step : RegLogicSteps) (p : Horizon r k t) : ExecutesSite r t 0x12cd :=
  logical (i := 0x12cd) (bs := [0x20,0xd0]) step p
    (Ops.pinned12cd (σ := Slot.Mem) (by decide)) rfl
    (fun _ => ⟨_, (.and_r8_r8 0xd0 (by decide) (by decide) (by decide)),
      FlagSet.empty _⟩)

theorem at12cf (step : RegLogicSteps) (p : Horizon r k t) : ExecutesSite r t 0x12cf :=
  logical (i := 0x12cf) (bs := [0x20,0xc8]) step p
    (Ops.pinned12cf (σ := Slot.Mem) (by decide)) rfl
    (fun _ => ⟨_, (.and_r8_r8 0xc8 (by decide) (by decide) (by decide)),
      FlagSet.empty _⟩)

theorem at12d1 (step : RegMove.Transport) (p : Horizon r k t) : ExecutesSite r t 0x12d1 :=
  move (i := 0x12d1) (bs := [0x0f,0xb6,0xc0]) step p
    (Ops.pinned12d1 (σ := Slot.Mem) (by decide)) rfl
    (.movzx_r32_r8 0xc0 (by decide) (by decide)) (by decide)

end JobChannel.HTTPS.Agent.ServiceElf.Transport.PollSites
