import Harness.Proofs.ProcessTransportSendSitesSteps

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.Sender
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView
open _root_.Harness.Proofs.ProcessSlotTransport
open JobChannel.Startup JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

variable {r : KernelRun} {k t i : Nat} {bs : List UInt8}

theorem at407 (p : Horizon r k t) (run : RegLogicSteps) : ExecutesSite r t 0x407 :=
  logic p run (i := 0x407) (bs := [0x83,0xE3,0x02])
    0 (Ops.pinned407 (σ := Slot.Mem) (by decide))
    (fun _ => ⟨_, .and_r32_imm8 0xe3 0x2 (by decide) (by decide), FlagSet.empty _⟩)

theorem at4df (p : Horizon r k t) (run : RegLogicSteps) : ExecutesSite r t 0x4df :=
  logic p run (i := 0x4df) (bs := [0xC1,0xE8,0x10])
    0 (Ops.pinned4df (σ := Slot.Mem) (by decide))
    (fun _ => ⟨_, .shr_r32_imm8 0xe8 0x10 (by decide) (by decide), FlagSet.empty _⟩)

theorem at4e5 (p : Horizon r k t) (run : RegLogicSteps) : ExecutesSite r t 0x4e5 :=
  logic p run (i := 0x4e5) (bs := [0x0F,0xC9])
    0 (Ops.pinned4e5 (σ := Slot.Mem) (by decide))
    (fun _ => ⟨_, .bswap_r32 0xc9 (by decide), FlagSet.empty _⟩)

theorem at4f7 (p : Horizon r k t) (run : RegLogicSteps) : ExecutesSite r t 0x4f7 :=
  logic p run (i := 0x4f7) (bs := [0xC1,0xEE,0x10])
    0 (Ops.pinned4f7 (σ := Slot.Mem) (by decide))
    (fun _ => ⟨_, .shr_r32_imm8 0xee 0x10 (by decide) (by decide), FlagSet.empty _⟩)

theorem at4fd (p : Horizon r k t) (run : RegLogicSteps) : ExecutesSite r t 0x4fd :=
  logic p run (i := 0x4fd) (bs := [0x0F,0xC9])
    0 (Ops.pinned4fd (σ := Slot.Mem) (by decide))
    (fun _ => ⟨_, .bswap_r32 0xc9 (by decide), FlagSet.empty _⟩)

theorem at505 (p : Horizon r k t) (run : RegLogicSteps) : ExecutesSite r t 0x505 :=
  logic p run (i := 0x505) (bs := [0x31,0xFF])
    0 (Ops.pinned505 (σ := Slot.Mem) (by decide))
    (fun _ => ⟨_, .xor_r32_r32 0xff (by decide), FlagSet.empty _⟩)

theorem at514 (p : Horizon r k t) (run : RegLogicSteps) : ExecutesSite r t 0x514 :=
  logic p run (i := 0x514) (bs := [0x66,0xC1,0xC1,0x08])
    0 (Ops.pinned514 (σ := Slot.Mem) (by decide))
    (fun _ => ⟨_, .rol_r16_imm8 0xc1 0x8 (by decide) (by decide), FlagSet.empty _⟩)

theorem at537 (p : Horizon r k t) (run : RegLogicSteps) : ExecutesSite r t 0x537 :=
  logic p run (i := 0x537) (bs := [0x41,0xC1,0xE8,0x10])
    0 (Ops.pinned537 (σ := Slot.Mem) (by decide))
    (fun _ => ⟨_, .shr_r32_imm8_rex 0x41 0xe8 0x10 (by decide) (by decide) (by decide), FlagSet.empty _⟩)

theorem at53b (p : Horizon r k t) (run : RegLogicSteps) : ExecutesSite r t 0x53b :=
  logic p run (i := 0x53b) (bs := [0x21,0xCF])
    0 (Ops.pinned53b (σ := Slot.Mem) (by decide))
    (fun _ => ⟨_, .and_r32_r32 0xcf (by decide), FlagSet.empty _⟩)

theorem at544 (p : Horizon r k t) (run : RegLogicSteps) : ExecutesSite r t 0x544 :=
  logic p run (i := 0x544) (bs := [0xF7,0xD7])
    0 (Ops.pinned544 (σ := Slot.Mem) (by decide))
    (fun _ => ⟨_, .not_r32 0xd7 (by decide) (by decide), FlagSet.empty _⟩)

theorem at546 (p : Horizon r k t) (run : RegLogicSteps) : ExecutesSite r t 0x546 :=
  logic p run (i := 0x546) (bs := [0x66,0xC1,0xC7,0x08])
    0 (Ops.pinned546 (σ := Slot.Mem) (by decide))
    (fun _ => ⟨_, .rol_r16_imm8 0xc7 0x8 (by decide) (by decide), FlagSet.empty _⟩)

theorem at551 (p : Horizon r k t) (run : RegLogicSteps) : ExecutesSite r t 0x551 :=
  logic p run (i := 0x551) (bs := [0x66,0xC1,0xC1,0x08])
    0 (Ops.pinned551 (σ := Slot.Mem) (by decide))
    (fun _ => ⟨_, .rol_r16_imm8 0xc1 0x8 (by decide) (by decide), FlagSet.empty _⟩)

theorem at57b (p : Horizon r k t) (run : RegLogicSteps) : ExecutesSite r t 0x57b :=
  logic p run (i := 0x57b) (bs := [0xC1,0xE9,0x18])
    0 (Ops.pinned57b (σ := Slot.Mem) (by decide))
    (fun _ => ⟨_, .shr_r32_imm8 0xe9 0x18 (by decide) (by decide), FlagSet.empty _⟩)

theorem at586 (p : Horizon r k t) (run : RegLogicSteps) : ExecutesSite r t 0x586 :=
  logic p run (i := 0x586) (bs := [0xC1,0xE9,0x10])
    0 (Ops.pinned586 (σ := Slot.Mem) (by decide))
    (fun _ => ⟨_, .shr_r32_imm8 0xe9 0x10 (by decide) (by decide), FlagSet.empty _⟩)

theorem at59e (p : Horizon r k t) (run : RegLogicSteps) : ExecutesSite r t 0x59e :=
  logic p run (i := 0x59e) (bs := [0xC1,0xE1,0x1B])
    0 (Ops.pinned59e (σ := Slot.Mem) (by decide))
    (fun _ => ⟨_, .shl_r32_imm8 0xe1 0x1b (by decide) (by decide), FlagSet.empty _⟩)

theorem at5a1 (p : Horizon r k t) (run : RegLogicSteps) : ExecutesSite r t 0x5a1 :=
  logic p run (i := 0x5a1) (bs := [0xC1,0xF9,0x1F])
    0 (Ops.pinned5a1 (σ := Slot.Mem) (by decide))
    (fun _ => ⟨_, .sar_r32_imm8 0xf9 0x1f (by decide) (by decide), FlagSet.empty _⟩)

theorem at5ac (p : Horizon r k t) (run : RegLogicSteps) : ExecutesSite r t 0x5ac :=
  logic p run (i := 0x5ac) (bs := [0xC1,0xEF,0x18])
    0 (Ops.pinned5ac (σ := Slot.Mem) (by decide))
    (fun _ => ⟨_, .shr_r32_imm8 0xef 0x18 (by decide) (by decide), FlagSet.empty _⟩)

theorem at5b8 (p : Horizon r k t) (run : RegLogicSteps) : ExecutesSite r t 0x5b8 :=
  logic p run (i := 0x5b8) (bs := [0xC1,0xEF,0x10])
    0 (Ops.pinned5b8 (σ := Slot.Mem) (by decide))
    (fun _ => ⟨_, .shr_r32_imm8 0xef 0x10 (by decide) (by decide), FlagSet.empty _⟩)

theorem at5d2 (p : Horizon r k t) (run : RegLogicSteps) : ExecutesSite r t 0x5d2 :=
  logic p run (i := 0x5d2) (bs := [0xC0,0xE1,0x02])
    0 (Ops.pinned5d2 (σ := Slot.Mem) (by decide))
    (fun _ => ⟨_, .shl_r8_imm8 0xe1 0x2 (by decide) (by decide) (by decide), FlagSet.empty _⟩)

theorem at610 (p : Horizon r k t) (run : RegLogicSteps) : ExecutesSite r t 0x610 :=
  logic p run (i := 0x610) (bs := [0x85,0xDB])
    64 (Ops.pinned610 (σ := Slot.Mem) (by decide))
    (fun _ => ⟨_, .test_r32_r32 0xdb (by decide), FlagSet.zf rfl⟩)

theorem at622 (p : Horizon r k t) (run : RegLogicSteps) : ExecutesSite r t 0x622 :=
  logic p run (i := 0x622) (bs := [0x48,0x85,0xD2])
    64 (Ops.pinned622 (σ := Slot.Mem) (by decide))
    (fun _ => ⟨_, .test_r64_r64 0x48 0xd2 (by decide) (by decide), FlagSet.zf rfl⟩)

theorem at651 (p : Horizon r k t) (run : RegLogicSteps) : ExecutesSite r t 0x651 :=
  logic p run (i := 0x651) (bs := [0xC1,0xE8,0x10])
    0 (Ops.pinned651 (σ := Slot.Mem) (by decide))
    (fun _ => ⟨_, .shr_r32_imm8 0xe8 0x10 (by decide) (by decide), FlagSet.empty _⟩)

theorem at657 (p : Horizon r k t) (run : RegLogicSteps) : ExecutesSite r t 0x657 :=
  logic p run (i := 0x657) (bs := [0xC1,0xEE,0x10])
    0 (Ops.pinned657 (σ := Slot.Mem) (by decide))
    (fun _ => ⟨_, .shr_r32_imm8 0xee 0x10 (by decide) (by decide), FlagSet.empty _⟩)

theorem at65f (p : Horizon r k t) (run : RegLogicSteps) : ExecutesSite r t 0x65f :=
  logic p run (i := 0x65f) (bs := [0x41,0x21,0xC9])
    0 (Ops.pinned65f (σ := Slot.Mem) (by decide))
    (fun _ => ⟨_, .and_r32_r32_rex 0x41 0xc9 (by decide) (by decide), FlagSet.empty _⟩)

theorem at662 (p : Horizon r k t) (run : RegLogicSteps) : ExecutesSite r t 0x662 :=
  logic p run (i := 0x662) (bs := [0x41,0x21,0xCA])
    0 (Ops.pinned662 (σ := Slot.Mem) (by decide))
    (fun _ => ⟨_, .and_r32_r32_rex 0x41 0xca (by decide) (by decide), FlagSet.empty _⟩)

theorem at67e (p : Horizon r k t) (run : RegLogicSteps) : ExecutesSite r t 0x67e :=
  logic p run (i := 0x67e) (bs := [0x66,0xC1,0xC6,0x08])
    0 (Ops.pinned67e (σ := Slot.Mem) (by decide))
    (fun _ => ⟨_, .rol_r16_imm8 0xc6 0x8 (by decide) (by decide), FlagSet.empty _⟩)

theorem at697 (p : Horizon r k t) (run : RegLogicSteps) : ExecutesSite r t 0x697 :=
  logic p run (i := 0x697) (bs := [0xF6,0xC2,0x01])
    64 (Ops.pinned697 (σ := Slot.Mem) (by decide))
    (fun _ => ⟨_, .test_r8_imm8_low 0xc2 0x1 (by decide) (by decide) (by decide), FlagSet.zf rfl⟩)

theorem at6a2 (p : Horizon r k t) (run : RegLogicSteps) : ExecutesSite r t 0x6a2 :=
  logic p run (i := 0x6a2) (bs := [0xC1,0xE1,0x08])
    0 (Ops.pinned6a2 (σ := Slot.Mem) (by decide))
    (fun _ => ⟨_, .shl_r32_imm8 0xe1 0x8 (by decide) (by decide), FlagSet.empty _⟩)

theorem at6b5 (p : Horizon r k t) (run : RegLogicSteps) : ExecutesSite r t 0x6b5 :=
  logic p run (i := 0x6b5) (bs := [0xC1,0xEA,0x10])
    0 (Ops.pinned6b5 (σ := Slot.Mem) (by decide))
    (fun _ => ⟨_, .shr_r32_imm8 0xea 0x10 (by decide) (by decide), FlagSet.empty _⟩)

theorem at6b8 (p : Horizon r k t) (run : RegLogicSteps) : ExecutesSite r t 0x6b8 :=
  logic p run (i := 0x6b8) (bs := [0x21,0xC8])
    0 (Ops.pinned6b8 (σ := Slot.Mem) (by decide))
    (fun _ => ⟨_, .and_r32_r32 0xc8 (by decide), FlagSet.empty _⟩)

theorem at6c0 (p : Horizon r k t) (run : RegLogicSteps) : ExecutesSite r t 0x6c0 :=
  logic p run (i := 0x6c0) (bs := [0xF7,0xD0])
    0 (Ops.pinned6c0 (σ := Slot.Mem) (by decide))
    (fun _ => ⟨_, .not_r32 0xd0 (by decide) (by decide), FlagSet.empty _⟩)

theorem at6c2 (p : Horizon r k t) (run : RegLogicSteps) : ExecutesSite r t 0x6c2 :=
  logic p run (i := 0x6c2) (bs := [0x66,0xC1,0xC0,0x08])
    0 (Ops.pinned6c2 (σ := Slot.Mem) (by decide))
    (fun _ => ⟨_, .rol_r16_imm8 0xc0 0x8 (by decide) (by decide), FlagSet.empty _⟩)

theorem at6cd (p : Horizon r k t) (run : RegLogicSteps) : ExecutesSite r t 0x6cd :=
  logic p run (i := 0x6cd) (bs := [0x31,0xDB])
    0 (Ops.pinned6cd (σ := Slot.Mem) (by decide))
    (fun _ => ⟨_, .xor_r32_r32 0xdb (by decide), FlagSet.empty _⟩)

theorem at6d6 (p : Horizon r k t) (run : RegLogicSteps) : ExecutesSite r t 0x6d6 :=
  logic p run (i := 0x6d6) (bs := [0xF6,0xC3,0x3F])
    64 (Ops.pinned6d6 (σ := Slot.Mem) (by decide))
    (fun _ => ⟨_, .test_r8_imm8_low 0xc3 0x3f (by decide) (by decide) (by decide), FlagSet.zf rfl⟩)

theorem at6e0 (p : Horizon r k t) (run : RegLogicSteps) : ExecutesSite r t 0x6e0 :=
  logic p run (i := 0x6e0) (bs := [0x85,0xC0])
    64 (Ops.pinned6e0 (σ := Slot.Mem) (by decide))
    (fun _ => ⟨_, .test_r32_r32 0xc0 (by decide), FlagSet.zf rfl⟩)

theorem at734 (p : Horizon r k t) (run : RegLogicSteps) : ExecutesSite r t 0x734 :=
  logic p run (i := 0x734) (bs := [0x31,0xC0])
    0 (Ops.pinned734 (σ := Slot.Mem) (by decide))
    (fun _ => ⟨_, .xor_r32_r32 0xc0 (by decide), FlagSet.empty _⟩)

end JobChannel.HTTPS.Agent.ServiceElf.Transport.Sender
