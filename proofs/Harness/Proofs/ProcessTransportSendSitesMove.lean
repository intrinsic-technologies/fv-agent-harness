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

theorem at3f5 (p : Horizon r k t) (run : RegMove.Transport) : ExecutesSite r t 0x3f5 :=
  move p run (i := 0x3f5) (bs := [0x48,0x89,0xE5])
    (.mov_r64_r64 0x48 0xe5 (by decide) (by decide))
    (Ops.pinned3f5 (σ := Slot.Mem) (by decide))

theorem at405 (p : Horizon r k t) (run : RegMove.Transport) : ExecutesSite r t 0x405 :=
  move p run (i := 0x405) (bs := [0x89,0xF3])
    (.mov_r32_r32 0xf3 (by decide))
    (Ops.pinned405 (σ := Slot.Mem) (by decide))

theorem at40a (p : Horizon r k t) (run : RegMove.Transport) : ExecutesSite r t 0x40a :=
  move p run (i := 0x40a) (bs := [0x4C,0x8D,0x24,0x59])
    (.lea_r64 0x4c (by decide) 4 (.sib 1 (some 3) 1 .none) (by decide) (by decide) (by decide))
    (Ops.pinned40a (σ := Slot.Mem) (by decide))

theorem at41b (p : Horizon r k t) (run : RegMove.Transport) : ExecutesSite r t 0x41b :=
  move p run (i := 0x41b) (bs := [0x48,0x8D,0x05,0xCA,0x70,0x02,0x00])
    (.lea_r64 0x48 (by decide) 0 (.rip 0x270ca) (by decide) (by decide) (by decide))
    (Ops.pinned41b (σ := Slot.Mem) (by decide))

theorem at433 (p : Horizon r k t) (run : RegMove.Transport) : ExecutesSite r t 0x433 :=
  move p run (i := 0x433) (bs := [0xB8,0xFF,0xFF,0xFF,0xFF])
    (.mov_r32_imm32 0xb8 (by decide) 0xffffffff)
    (Ops.pinned433 (σ := Slot.Mem) (by decide))

theorem at43d (p : Horizon r k t) (run : RegMove.Transport) : ExecutesSite r t 0x43d :=
  move p run (i := 0x43d) (bs := [0x41,0x89,0xF5])
    (.mov_r32_r32_rex 0x41 0xf5 (by decide) (by decide))
    (Ops.pinned43d (σ := Slot.Mem) (by decide))

theorem at447 (p : Horizon r k t) (run : RegMove.Transport) : ExecutesSite r t 0x447 :=
  move p run (i := 0x447) (bs := [0x48,0x8D,0x04,0x1B])
    (.lea_r64 0x48 (by decide) 0 (.sib 3 (some 3) 0 .none) (by decide) (by decide) (by decide))
    (Ops.pinned447 (σ := Slot.Mem) (by decide))

theorem at44f (p : Horizon r k t) (run : RegMove.Transport) : ExecutesSite r t 0x44f :=
  move p run (i := 0x44f) (bs := [0x48,0x8D,0x44,0x1B,0x14])
    (.lea_r64 0x48 (by decide) 0 (.sib 3 (some 3) 0 (.d8 0x14)) (by decide) (by decide) (by decide))
    (Ops.pinned44f (σ := Slot.Mem) (by decide))

theorem at45c (p : Horizon r k t) (run : RegMove.Transport) : ExecutesSite r t 0x45c :=
  move p run (i := 0x45c) (bs := [0x4C,0x8D,0x74,0x59,0x36])
    (.lea_r64 0x4c (by decide) 6 (.sib 1 (some 3) 1 (.d8 0x36)) (by decide) (by decide) (by decide))
    (Ops.pinned45c (σ := Slot.Mem) (by decide))

theorem at461 (p : Horizon r k t) (run : RegMove.Transport) : ExecutesSite r t 0x461 :=
  move p run (i := 0x461) (bs := [0x4C,0x8D,0x3D,0xB8,0xEE,0x05,0x00])
    (.lea_r64 0x4c (by decide) 7 (.rip 0x5eeb8) (by decide) (by decide) (by decide))
    (Ops.pinned461 (σ := Slot.Mem) (by decide))

theorem at468 (p : Horizon r k t) (run : RegMove.Transport) : ExecutesSite r t 0x468 :=
  move p run (i := 0x468) (bs := [0x48,0x8D,0x35,0x17,0xEE,0x02,0x00])
    (.lea_r64 0x48 (by decide) 6 (.rip 0x2ee17) (by decide) (by decide) (by decide))
    (Ops.pinned468 (σ := Slot.Mem) (by decide))

theorem at46f (p : Horizon r k t) (run : RegMove.Transport) : ExecutesSite r t 0x46f :=
  move p run (i := 0x46f) (bs := [0xBA,0x06,0x00,0x00,0x00])
    (.mov_r32_imm32 0xba (by decide) 0x6)
    (Ops.pinned46f (σ := Slot.Mem) (by decide))

theorem at474 (p : Horizon r k t) (run : RegMove.Transport) : ExecutesSite r t 0x474 :=
  move p run (i := 0x474) (bs := [0x4C,0x89,0xFF])
    (.mov_r64_r64 0x4c 0xff (by decide) (by decide))
    (Ops.pinned474 (σ := Slot.Mem) (by decide))

theorem at47c (p : Horizon r k t) (run : RegMove.Transport) : ExecutesSite r t 0x47c :=
  move p run (i := 0x47c) (bs := [0x48,0x8D,0x35,0xFD,0xED,0x02,0x00])
    (.lea_r64 0x48 (by decide) 6 (.rip 0x2edfd) (by decide) (by decide) (by decide))
    (Ops.pinned47c (σ := Slot.Mem) (by decide))

theorem at483 (p : Horizon r k t) (run : RegMove.Transport) : ExecutesSite r t 0x483 :=
  move p run (i := 0x483) (bs := [0x48,0x8D,0x3D,0x9C,0xEE,0x05,0x00])
    (.lea_r64 0x48 (by decide) 7 (.rip 0x5ee9c) (by decide) (by decide) (by decide))
    (Ops.pinned483 (σ := Slot.Mem) (by decide))

theorem at48a (p : Horizon r k t) (run : RegMove.Transport) : ExecutesSite r t 0x48a :=
  move p run (i := 0x48a) (bs := [0xBA,0x06,0x00,0x00,0x00])
    (.mov_r32_imm32 0xba (by decide) 0x6)
    (Ops.pinned48a (σ := Slot.Mem) (by decide))

theorem at49e (p : Horizon r k t) (run : RegMove.Transport) : ExecutesSite r t 0x49e :=
  move p run (i := 0x49e) (bs := [0x41,0x8D,0x44,0x24,0x14])
    (.lea_r32_rex 0x41 (by decide) 0 (.sib 12 none 0 (.d8 0x14)) (by decide) (by decide) (by decide))
    (Ops.pinned49e (σ := Slot.Mem) (by decide))

theorem at4dc (p : Horizon r k t) (run : RegMove.Transport) : ExecutesSite r t 0x4dc :=
  move p run (i := 0x4dc) (bs := [0x44,0x89,0xC8])
    (.mov_r32_r32_rex 0x44 0xc8 (by decide) (by decide))
    (Ops.pinned4dc (σ := Slot.Mem) (by decide))

theorem at4e2 (p : Horizon r k t) (run : RegMove.Transport) : ExecutesSite r t 0x4e2 :=
  move p run (i := 0x4e2) (bs := [0x44,0x89,0xC9])
    (.mov_r32_r32_rex 0x44 0xc9 (by decide) (by decide))
    (Ops.pinned4e2 (σ := Slot.Mem) (by decide))

theorem at4f4 (p : Horizon r k t) (run : RegMove.Transport) : ExecutesSite r t 0x4f4 :=
  move p run (i := 0x4f4) (bs := [0x44,0x89,0xD6])
    (.mov_r32_r32_rex 0x44 0xd6 (by decide) (by decide))
    (Ops.pinned4f4 (σ := Slot.Mem) (by decide))

theorem at4fa (p : Horizon r k t) (run : RegMove.Transport) : ExecutesSite r t 0x4fa :=
  move p run (i := 0x4fa) (bs := [0x44,0x89,0xD1])
    (.mov_r32_r32_rex 0x44 0xd1 (by decide) (by decide))
    (Ops.pinned4fa (σ := Slot.Mem) (by decide))

theorem at507 (p : Horizon r k t) (run : RegMove.Transport) : ExecutesSite r t 0x507 :=
  move p run (i := 0x507) (bs := [0x49,0xC7,0xC0,0xFE,0xFF,0xFF,0xFF])
    (.mov_r64_imm32 0x49 0xc0 (by decide) (by decide) (by decide) 0xfffffffe)
    (Ops.pinned507 (σ := Slot.Mem) (by decide))

theorem at518 (p : Horizon r k t) (run : RegMove.Transport) : ExecutesSite r t 0x518 :=
  move p run (i := 0x518) (bs := [0x0F,0xB7,0xC9])
    (.movzx_r32_r16 0xc9 (by decide))
    (Ops.pinned518 (σ := Slot.Mem) (by decide))

theorem at52f (p : Horizon r k t) (run : RegMove.Transport) : ExecutesSite r t 0x52f :=
  move p run (i := 0x52f) (bs := [0xB9,0xFF,0xFF,0x00,0x00])
    (.mov_r32_imm32 0xb9 (by decide) 0xffff)
    (Ops.pinned52f (σ := Slot.Mem) (by decide))

theorem at534 (p : Horizon r k t) (run : RegMove.Transport) : ExecutesSite r t 0x534 :=
  move p run (i := 0x534) (bs := [0x41,0x89,0xF8])
    (.mov_r32_r32_rex 0x41 0xf8 (by decide) (by decide))
    (Ops.pinned534 (σ := Slot.Mem) (by decide))

theorem at579 (p : Horizon r k t) (run : RegMove.Transport) : ExecutesSite r t 0x579 :=
  move p run (i := 0x579) (bs := [0x89,0xD1])
    (.mov_r32_r32 0xd1 (by decide))
    (Ops.pinned579 (σ := Slot.Mem) (by decide))

theorem at584 (p : Horizon r k t) (run : RegMove.Transport) : ExecutesSite r t 0x584 :=
  move p run (i := 0x584) (bs := [0x89,0xD1])
    (.mov_r32_r32 0xd1 (by decide))
    (Ops.pinned584 (σ := Slot.Mem) (by decide))

theorem at59b (p : Horizon r k t) (run : RegMove.Transport) : ExecutesSite r t 0x59b :=
  move p run (i := 0x59b) (bs := [0x44,0x89,0xE9])
    (.mov_r32_r32_rex 0x44 0xe9 (by decide) (by decide))
    (Ops.pinned59b (σ := Slot.Mem) (by decide))

theorem at5aa (p : Horizon r k t) (run : RegMove.Transport) : ExecutesSite r t 0x5aa :=
  move p run (i := 0x5aa) (bs := [0x89,0xCF])
    (.mov_r32_r32 0xcf (by decide))
    (Ops.pinned5aa (σ := Slot.Mem) (by decide))

theorem at5b6 (p : Horizon r k t) (run : RegMove.Transport) : ExecutesSite r t 0x5b6 :=
  move p run (i := 0x5b6) (bs := [0x89,0xCF])
    (.mov_r32_r32 0xcf (by decide))
    (Ops.pinned5b6 (σ := Slot.Mem) (by decide))

theorem at5e2 (p : Horizon r k t) (run : RegMove.Transport) : ExecutesSite r t 0x5e2 :=
  move p run (i := 0x5e2) (bs := [0xB9,0x00,0x00,0x01,0x00])
    (.mov_r32_imm32 0xb9 (by decide) 0x10000)
    (Ops.pinned5e2 (σ := Slot.Mem) (by decide))

theorem at5ee (p : Horizon r k t) (run : RegMove.Transport) : ExecutesSite r t 0x5ee :=
  move p run (i := 0x5ee) (bs := [0xBF,0x00,0x40,0x00,0x00])
    (.mov_r32_imm32 0xbf (by decide) 0x4000)
    (Ops.pinned5ee (σ := Slot.Mem) (by decide))

theorem at62b (p : Horizon r k t) (run : RegMove.Transport) : ExecutesSite r t 0x62b :=
  move p run (i := 0x62b) (bs := [0x4A,0x8D,0x3C,0x38])
    (.lea_r64 0x4a (by decide) 7 (.sib 0 (some 15) 0 .none) (by decide) (by decide) (by decide))
    (Ops.pinned62b (σ := Slot.Mem) (by decide))

theorem at64e (p : Horizon r k t) (run : RegMove.Transport) : ExecutesSite r t 0x64e :=
  move p run (i := 0x64e) (bs := [0x44,0x89,0xC8])
    (.mov_r32_r32_rex 0x44 0xc8 (by decide) (by decide))
    (Ops.pinned64e (σ := Slot.Mem) (by decide))

theorem at654 (p : Horizon r k t) (run : RegMove.Transport) : ExecutesSite r t 0x654 :=
  move p run (i := 0x654) (bs := [0x44,0x89,0xD6])
    (.mov_r32_r32_rex 0x44 0xd6 (by decide) (by decide))
    (Ops.pinned654 (σ := Slot.Mem) (by decide))

theorem at65a (p : Horizon r k t) (run : RegMove.Transport) : ExecutesSite r t 0x65a :=
  move p run (i := 0x65a) (bs := [0xB9,0xFF,0xFF,0x00,0x00])
    (.mov_r32_imm32 0xb9 (by decide) 0xffff)
    (Ops.pinned65a (σ := Slot.Mem) (by decide))

theorem at673 (p : Horizon r k t) (run : RegMove.Transport) : ExecutesSite r t 0x673 :=
  move p run (i := 0x673) (bs := [0xB9,0x23,0x00,0x00,0x00])
    (.mov_r32_imm32 0xb9 (by decide) 0x23)
    (Ops.pinned673 (σ := Slot.Mem) (by decide))

theorem at682 (p : Horizon r k t) (run : RegMove.Transport) : ExecutesSite r t 0x682 :=
  move p run (i := 0x682) (bs := [0x0F,0xB7,0xF6])
    (.movzx_r32_r16 0xf6 (by decide))
    (Ops.pinned682 (σ := Slot.Mem) (by decide))

theorem at687 (p : Horizon r k t) (run : RegMove.Transport) : ExecutesSite r t 0x687 :=
  move p run (i := 0x687) (bs := [0x48,0x8D,0x71,0x02])
    (.lea_r64 0x48 (by decide) 6 (.base 1 (.d8 0x2)) (by decide) (by decide) (by decide))
    (Ops.pinned687 (σ := Slot.Mem) (by decide))

theorem at692 (p : Horizon r k t) (run : RegMove.Transport) : ExecutesSite r t 0x692 :=
  move p run (i := 0x692) (bs := [0x48,0x89,0xF1])
    (.mov_r64_r64 0x48 0xf1 (by decide) (by decide))
    (Ops.pinned692 (σ := Slot.Mem) (by decide))

theorem at6ae (p : Horizon r k t) (run : RegMove.Transport) : ExecutesSite r t 0x6ae :=
  move p run (i := 0x6ae) (bs := [0xB9,0xFF,0xFF,0x00,0x00])
    (.mov_r32_imm32 0xb9 (by decide) 0xffff)
    (Ops.pinned6ae (σ := Slot.Mem) (by decide))

theorem at6b3 (p : Horizon r k t) (run : RegMove.Transport) : ExecutesSite r t 0x6b3 :=
  move p run (i := 0x6b3) (bs := [0x89,0xC2])
    (.mov_r32_r32 0xc2 (by decide))
    (Ops.pinned6b3 (σ := Slot.Mem) (by decide))

theorem at6cf (p : Horizon r k t) (run : RegMove.Transport) : ExecutesSite r t 0x6cf :=
  move p run (i := 0x6cf) (bs := [0x4C,0x8D,0x3D,0x4A,0xEC,0x05,0x00])
    (.lea_r64 0x4c (by decide) 7 (.rip 0x5ec4a) (by decide) (by decide) (by decide))
    (Ops.pinned6cf (σ := Slot.Mem) (by decide))

theorem at6e4 (p : Horizon r k t) (run : RegMove.Transport) : ExecutesSite r t 0x6e4 :=
  move p run (i := 0x6e4) (bs := [0xBF,0x22,0x00,0x00,0x00])
    (.mov_r32_imm32 0xbf (by decide) 0x22)
    (Ops.pinned6e4 (σ := Slot.Mem) (by decide))

theorem at6e9 (p : Horizon r k t) (run : RegMove.Transport) : ExecutesSite r t 0x6e9 :=
  move p run (i := 0x6e9) (bs := [0x4C,0x89,0xFE])
    (.mov_r64_r64 0x4c 0xfe (by decide) (by decide))
    (Ops.pinned6e9 (σ := Slot.Mem) (by decide))

theorem at6ec (p : Horizon r k t) (run : RegMove.Transport) : ExecutesSite r t 0x6ec :=
  move p run (i := 0x6ec) (bs := [0x4C,0x89,0xF2])
    (.mov_r64_r64 0x4c 0xf2 (by decide) (by decide))
    (Ops.pinned6ec (σ := Slot.Mem) (by decide))

theorem at716 (p : Horizon r k t) (run : RegMove.Transport) : ExecutesSite r t 0x716 :=
  move p run (i := 0x716) (bs := [0x48,0x8D,0x05,0x35,0x6C,0x02,0x00])
    (.lea_r64 0x48 (by decide) 0 (.rip 0x26c35) (by decide) (by decide) (by decide))
    (Ops.pinned716 (σ := Slot.Mem) (by decide))

theorem at745 (p : Horizon r k t) (run : RegMove.Transport) : ExecutesSite r t 0x745 :=
  move p run (i := 0x745) (bs := [0x48,0x8D,0x05,0x59,0x70,0x02,0x00])
    (.lea_r64 0x48 (by decide) 0 (.rip 0x27059) (by decide) (by decide) (by decide))
    (Ops.pinned745 (σ := Slot.Mem) (by decide))

theorem at751 (p : Horizon r k t) (run : RegMove.Transport) : ExecutesSite r t 0x751 :=
  move p run (i := 0x751) (bs := [0x48,0x8D,0x05,0x39,0x6A,0x02,0x00])
    (.lea_r64 0x48 (by decide) 0 (.rip 0x26a39) (by decide) (by decide) (by decide))
    (Ops.pinned751 (σ := Slot.Mem) (by decide))

end JobChannel.HTTPS.Agent.ServiceElf.Transport.Sender
