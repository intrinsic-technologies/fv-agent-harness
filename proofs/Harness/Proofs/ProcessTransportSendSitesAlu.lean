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

theorem at401 (p : Horizon r k t) (run : RegAluSteps) : ExecutesSite r t 0x401 :=
  arithmetic p run (i := 0x401) (bs := [0x48,0x83,0xEC,0x28])
    (.sub_r64_imm8 0x48 0xec 0x28 (by decide) (by decide) (by decide))
    (Ops.pinned401 (σ := Slot.Mem) (by decide))

theorem at40e (p : Horizon r k t) (run : RegAluSteps) : ExecutesSite r t 0x40e :=
  arithmetic p run (i := 0x40e) (bs := [0x49,0x83,0xC4,0x14])
    (.add_r64_imm8 0x49 0xc4 0x14 (by decide) (by decide) (by decide))
    (Ops.pinned40e (σ := Slot.Mem) (by decide))

theorem at412 (p : Horizon r k t) (run : RegAluSteps) : ExecutesSite r t 0x412 :=
  arithmetic p run (i := 0x412) (bs := [0x49,0x81,0xFC,0xC9,0x05,0x00,0x00])
    (.cmp_r64_imm32 0x49 0xfc 0x5c9 (by decide) (by decide) (by decide))
    (Ops.pinned412 (σ := Slot.Mem) (by decide))

theorem at51b (p : Horizon r k t) (run : RegAluSteps) : ExecutesSite r t 0x51b :=
  arithmetic p run (i := 0x51b) (bs := [0x01,0xCF])
    (.add_r32_r32 0xcf (by decide))
    (Ops.pinned51b (σ := Slot.Mem) (by decide))

theorem at51d (p : Horizon r k t) (run : RegAluSteps) : ExecutesSite r t 0x51d :=
  arithmetic p run (i := 0x51d) (bs := [0x49,0x83,0xC0,0x02])
    (.add_r64_imm8 0x49 0xc0 0x2 (by decide) (by decide) (by decide))
    (Ops.pinned51d (σ := Slot.Mem) (by decide))

theorem at521 (p : Horizon r k t) (run : RegAluSteps) : ExecutesSite r t 0x521 :=
  arithmetic p run (i := 0x521) (bs := [0x49,0x83,0xF8,0x12])
    (.cmp_r64_imm8 0x49 0xf8 0x12 (by decide) (by decide) (by decide))
    (Ops.pinned521 (σ := Slot.Mem) (by decide))

theorem at527 (p : Horizon r k t) (run : RegAluSteps) : ExecutesSite r t 0x527 :=
  arithmetic p run (i := 0x527) (bs := [0x81,0xFF,0x00,0x00,0x01,0x00])
    (.cmp_r32_imm32 0xff 0x10000 (by decide) (by decide))
    (Ops.pinned527 (σ := Slot.Mem) (by decide))

theorem at53d (p : Horizon r k t) (run : RegAluSteps) : ExecutesSite r t 0x53d :=
  arithmetic p run (i := 0x53d) (bs := [0x44,0x01,0xC7])
    (.add_r32_r32_rex 0x44 0xc7 (by decide) (by decide))
    (Ops.pinned53d (σ := Slot.Mem) (by decide))

theorem at540 (p : Horizon r k t) (run : RegAluSteps) : ExecutesSite r t 0x540 :=
  arithmetic p run (i := 0x540) (bs := [0x39,0xCF])
    (.cmp_r32_r32 0xcf (by decide))
    (Ops.pinned540 (σ := Slot.Mem) (by decide))

theorem at5f3 (p : Horizon r k t) (run : RegAluSteps) : ExecutesSite r t 0x5f3 :=
  arithmetic p run (i := 0x5f3) (bs := [0x48,0x39,0xF9])
    (.cmp_r64_r64 0x48 0xf9 (by decide) (by decide))
    (Ops.pinned5f3 (σ := Slot.Mem) (by decide))

theorem at62f (p : Horizon r k t) (run : RegAluSteps) : ExecutesSite r t 0x62f :=
  arithmetic p run (i := 0x62f) (bs := [0x48,0x83,0xC7,0x36])
    (.add_r64_imm8 0x48 0xc7 0x36 (by decide) (by decide) (by decide))
    (Ops.pinned62f (σ := Slot.Mem) (by decide))

theorem at665 (p : Horizon r k t) (run : RegAluSteps) : ExecutesSite r t 0x665 :=
  arithmetic p run (i := 0x665) (bs := [0x44,0x01,0xE0])
    (.add_r32_r32_rex 0x44 0xe0 (by decide) (by decide))
    (Ops.pinned665 (σ := Slot.Mem) (by decide))

theorem at668 (p : Horizon r k t) (run : RegAluSteps) : ExecutesSite r t 0x668 :=
  arithmetic p run (i := 0x668) (bs := [0x01,0xF0])
    (.add_r32_r32 0xf0 (by decide))
    (Ops.pinned668 (σ := Slot.Mem) (by decide))

theorem at66a (p : Horizon r k t) (run : RegAluSteps) : ExecutesSite r t 0x66a :=
  arithmetic p run (i := 0x66a) (bs := [0x44,0x01,0xC8])
    (.add_r32_r32_rex 0x44 0xc8 (by decide) (by decide))
    (Ops.pinned66a (σ := Slot.Mem) (by decide))

theorem at66d (p : Horizon r k t) (run : RegAluSteps) : ExecutesSite r t 0x66d :=
  arithmetic p run (i := 0x66d) (bs := [0x44,0x01,0xD0])
    (.add_r32_r32_rex 0x44 0xd0 (by decide) (by decide))
    (Ops.pinned66d (σ := Slot.Mem) (by decide))

theorem at670 (p : Horizon r k t) (run : RegAluSteps) : ExecutesSite r t 0x670 :=
  arithmetic p run (i := 0x670) (bs := [0x83,0xC0,0x06])
    (.add_r32_imm8 0xc0 0x6 (by decide) (by decide))
    (Ops.pinned670 (σ := Slot.Mem) (by decide))

theorem at685 (p : Horizon r k t) (run : RegAluSteps) : ExecutesSite r t 0x685 :=
  arithmetic p run (i := 0x685) (bs := [0x01,0xF0])
    (.add_r32_r32 0xf0 (by decide))
    (Ops.pinned685 (σ := Slot.Mem) (by decide))

theorem at68b (p : Horizon r k t) (run : RegAluSteps) : ExecutesSite r t 0x68b :=
  arithmetic p run (i := 0x68b) (bs := [0x48,0x83,0xC1,0xE0])
    (.add_r64_imm8 0x48 0xc1 0xe0 (by decide) (by decide) (by decide))
    (Ops.pinned68b (σ := Slot.Mem) (by decide))

theorem at68f (p : Horizon r k t) (run : RegAluSteps) : ExecutesSite r t 0x68f :=
  arithmetic p run (i := 0x68f) (bs := [0x4C,0x39,0xE1])
    (.cmp_r64_r64 0x4c 0xe1 (by decide) (by decide))
    (Ops.pinned68f (σ := Slot.Mem) (by decide))

theorem at6a5 (p : Horizon r k t) (run : RegAluSteps) : ExecutesSite r t 0x6a5 :=
  arithmetic p run (i := 0x6a5) (bs := [0x01,0xC8])
    (.add_r32_r32 0xc8 (by decide))
    (Ops.pinned6a5 (σ := Slot.Mem) (by decide))

theorem at6a7 (p : Horizon r k t) (run : RegAluSteps) : ExecutesSite r t 0x6a7 :=
  arithmetic p run (i := 0x6a7) (bs := [0x3D,0x00,0x00,0x01,0x00])
    (.cmp_eax_imm32 0x10000)
    (Ops.pinned6a7 (σ := Slot.Mem) (by decide))

theorem at6ba (p : Horizon r k t) (run : RegAluSteps) : ExecutesSite r t 0x6ba :=
  arithmetic p run (i := 0x6ba) (bs := [0x01,0xD0])
    (.add_r32_r32 0xd0 (by decide))
    (Ops.pinned6ba (σ := Slot.Mem) (by decide))

theorem at6bc (p : Horizon r k t) (run : RegAluSteps) : ExecutesSite r t 0x6bc :=
  arithmetic p run (i := 0x6bc) (bs := [0x39,0xC8])
    (.cmp_r32_r32 0xc8 (by decide))
    (Ops.pinned6bc (σ := Slot.Mem) (by decide))

theorem at6f4 (p : Horizon r k t) (run : RegAluSteps) : ExecutesSite r t 0x6f4 :=
  arithmetic p run (i := 0x6f4) (bs := [0x4C,0x39,0xF0])
    (.cmp_r64_r64 0x4c 0xf0 (by decide) (by decide))
    (Ops.pinned6f4 (σ := Slot.Mem) (by decide))

theorem at6f9 (p : Horizon r k t) (run : RegAluSteps) : ExecutesSite r t 0x6f9 :=
  arithmetic p run (i := 0x6f9) (bs := [0x81,0xFB,0x3F,0x42,0x0F,0x00])
    (.cmp_r32_imm32 0xfb 0xf423f (by decide) (by decide))
    (Ops.pinned6f9 (σ := Slot.Mem) (by decide))

theorem at701 (p : Horizon r k t) (run : RegAluSteps) : ExecutesSite r t 0x701 :=
  arithmetic p run (i := 0x701) (bs := [0xFF,0xC3])
    (.inc_r32 0xc3 (by decide) (by decide))
    (Ops.pinned701 (σ := Slot.Mem) (by decide))

theorem at703 (p : Horizon r k t) (run : RegAluSteps) : ExecutesSite r t 0x703 :=
  arithmetic p run (i := 0x703) (bs := [0x48,0x83,0xF8,0xF5])
    (.cmp_r64_imm8 0x48 0xf8 0xf5 (by decide) (by decide) (by decide))
    (Ops.pinned703 (σ := Slot.Mem) (by decide))

theorem at709 (p : Horizon r k t) (run : RegAluSteps) : ExecutesSite r t 0x709 :=
  arithmetic p run (i := 0x709) (bs := [0x48,0x83,0xF8,0xF3])
    (.cmp_r64_imm8 0x48 0xf8 0xf3 (by decide) (by decide) (by decide))
    (Ops.pinned709 (σ := Slot.Mem) (by decide))

theorem at736 (p : Horizon r k t) (run : RegAluSteps) : ExecutesSite r t 0x736 :=
  arithmetic p run (i := 0x736) (bs := [0x48,0x83,0xC4,0x28])
    (.add_r64_imm8 0x48 0xc4 0x28 (by decide) (by decide) (by decide))
    (Ops.pinned736 (σ := Slot.Mem) (by decide))

end JobChannel.HTTPS.Agent.ServiceElf.Transport.Sender
