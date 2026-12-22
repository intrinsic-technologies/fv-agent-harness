import Harness.Proofs.ProcessTransportSendSitesData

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

theorem at429 (p : Horizon r k t) (run : StoreSteps) : ExecutesSite r t 0x429 :=
  store p run (i := 0x429) (bs := [0xC7,0x05,0x91,0xEE,0x02,0x00,0x04,0x00,0x00,0x00])
    (.mov_m32_imm32 (.rip 0x2ee91) (by decide) (by decide) (by decide) 0x4)
    (Ops.pinned429 (σ := Slot.Mem) (by decide))

theorem at440 (p : Horizon r k t) (run : StoreSteps) : ExecutesSite r t 0x440 :=
  store p run (i := 0x440) (bs := [0x89,0x7D,0xCC])
    (.mov_m32_r32_low 7 (.base 5 (.d8 0xcc)) (by decide) (by decide) (by decide))
    (Ops.pinned440 (σ := Slot.Mem) (by decide))

theorem at494 (p : Horizon r k t) (run : StoreSteps) : ExecutesSite r t 0x494 :=
  store p run (i := 0x494) (bs := [0xC7,0x05,0x8E,0xEE,0x05,0x00,0x08,0x00,0x45,0x00])
    (.mov_m32_imm32 (.rip 0x5ee8e) (by decide) (by decide) (by decide) 0x450008)
    (Ops.pinned494 (σ := Slot.Mem) (by decide))

theorem at4a3 (p : Horizon r k t) (run : StoreSteps) : ExecutesSite r t 0x4a3 :=
  store p run (i := 0x4a3) (bs := [0x88,0x25,0x87,0xEE,0x05,0x00])
    (.mov_m8_r8_norex 4 (.rip 0x5ee87) (by decide) (by decide) (by decide))
    (Ops.pinned4a3 (σ := Slot.Mem) (by decide))

theorem at4a9 (p : Horizon r k t) (run : StoreSteps) : ExecutesSite r t 0x4a9 :=
  store p run (i := 0x4a9) (bs := [0x88,0x05,0x82,0xEE,0x05,0x00])
    (.mov_m8_r8 0 (by decide) (.rip 0x5ee82) (by decide) (by decide) (by decide))
    (Ops.pinned4a9 (σ := Slot.Mem) (by decide))

theorem at4b6 (p : Horizon r k t) (run : StoreSteps) : ExecutesSite r t 0x4b6 :=
  store p run (i := 0x4b6) (bs := [0x88,0x25,0x76,0xEE,0x05,0x00])
    (.mov_m8_r8_norex 4 (.rip 0x5ee76) (by decide) (by decide) (by decide))
    (Ops.pinned4b6 (σ := Slot.Mem) (by decide))

theorem at4bc (p : Horizon r k t) (run : StoreSteps) : ExecutesSite r t 0x4bc :=
  store p run (i := 0x4bc) (bs := [0x88,0x05,0x71,0xEE,0x05,0x00])
    (.mov_m8_r8 0 (by decide) (.rip 0x5ee71) (by decide) (by decide) (by decide))
    (Ops.pinned4bc (σ := Slot.Mem) (by decide))

theorem at4c2 (p : Horizon r k t) (run : StoreSteps) : ExecutesSite r t 0x4c2 :=
  store p run (i := 0x4c2) (bs := [0xC7,0x05,0x68,0xEE,0x05,0x00,0x40,0x00,0x40,0x06])
    (.mov_m32_imm32 (.rip 0x5ee68) (by decide) (by decide) (by decide) 0x6400040)
    (Ops.pinned4c2 (σ := Slot.Mem) (by decide))

theorem at4cc (p : Horizon r k t) (run : StoreSteps) : ExecutesSite r t 0x4cc :=
  store p run (i := 0x4cc) (bs := [0x66,0xC7,0x05,0x63,0xEE,0x05,0x00,0x00,0x00])
    (.mov_m16_imm16 (.rip 0x5ee63) (by decide) (by decide) (by decide) 0x0)
    (Ops.pinned4cc (σ := Slot.Mem) (by decide))

theorem at4e7 (p : Horizon r k t) (run : StoreSteps) : ExecutesSite r t 0x4e7 :=
  store p run (i := 0x4e7) (bs := [0x89,0x0D,0x4D,0xEE,0x05,0x00])
    (.mov_m32_r32_low 1 (.rip 0x5ee4d) (by decide) (by decide) (by decide))
    (Ops.pinned4e7 (σ := Slot.Mem) (by decide))

theorem at4ff (p : Horizon r k t) (run : StoreSteps) : ExecutesSite r t 0x4ff :=
  store p run (i := 0x4ff) (bs := [0x89,0x0D,0x39,0xEE,0x05,0x00])
    (.mov_m32_r32_low 1 (.rip 0x5ee39) (by decide) (by decide) (by decide))
    (Ops.pinned4ff (σ := Slot.Mem) (by decide))

theorem at555 (p : Horizon r k t) (run : StoreSteps) : ExecutesSite r t 0x555 :=
  store p run (i := 0x555) (bs := [0x66,0x89,0x3D,0xDC,0xED,0x05,0x00])
    (.mov_m16_r16 7 (.rip 0x5eddc) (by decide) (by decide) (by decide))
    (Ops.pinned555 (σ := Slot.Mem) (by decide))

theorem at55c (p : Horizon r k t) (run : StoreSteps) : ExecutesSite r t 0x55c :=
  store p run (i := 0x55c) (bs := [0x66,0x89,0x0D,0xDF,0xED,0x05,0x00])
    (.mov_m16_r16 1 (.rip 0x5eddf) (by decide) (by decide) (by decide))
    (Ops.pinned55c (σ := Slot.Mem) (by decide))

theorem at56a (p : Horizon r k t) (run : StoreSteps) : ExecutesSite r t 0x56a :=
  store p run (i := 0x56a) (bs := [0x88,0x2D,0xD4,0xED,0x05,0x00])
    (.mov_m8_r8_norex 5 (.rip 0x5edd4) (by decide) (by decide) (by decide))
    (Ops.pinned56a (σ := Slot.Mem) (by decide))

theorem at570 (p : Horizon r k t) (run : StoreSteps) : ExecutesSite r t 0x570 :=
  store p run (i := 0x570) (bs := [0x88,0x0D,0xCF,0xED,0x05,0x00])
    (.mov_m8_r8 1 (by decide) (.rip 0x5edcf) (by decide) (by decide) (by decide))
    (Ops.pinned570 (σ := Slot.Mem) (by decide))

theorem at57e (p : Horizon r k t) (run : StoreSteps) : ExecutesSite r t 0x57e :=
  store p run (i := 0x57e) (bs := [0x88,0x0D,0xC2,0xED,0x05,0x00])
    (.mov_m8_r8 1 (by decide) (.rip 0x5edc2) (by decide) (by decide) (by decide))
    (Ops.pinned57e (σ := Slot.Mem) (by decide))

theorem at589 (p : Horizon r k t) (run : StoreSteps) : ExecutesSite r t 0x589 :=
  store p run (i := 0x589) (bs := [0x88,0x0D,0xB8,0xED,0x05,0x00])
    (.mov_m8_r8 1 (by decide) (.rip 0x5edb8) (by decide) (by decide) (by decide))
    (Ops.pinned589 (σ := Slot.Mem) (by decide))

theorem at58f (p : Horizon r k t) (run : StoreSteps) : ExecutesSite r t 0x58f :=
  store p run (i := 0x58f) (bs := [0x88,0x35,0xB3,0xED,0x05,0x00])
    (.mov_m8_r8_norex 6 (.rip 0x5edb3) (by decide) (by decide) (by decide))
    (Ops.pinned58f (σ := Slot.Mem) (by decide))

theorem at595 (p : Horizon r k t) (run : StoreSteps) : ExecutesSite r t 0x595 :=
  store p run (i := 0x595) (bs := [0x88,0x15,0xAE,0xED,0x05,0x00])
    (.mov_m8_r8 2 (by decide) (.rip 0x5edae) (by decide) (by decide) (by decide))
    (Ops.pinned595 (σ := Slot.Mem) (by decide))

theorem at5af (p : Horizon r k t) (run : StoreSteps) : ExecutesSite r t 0x5af :=
  store p run (i := 0x5af) (bs := [0x40,0x88,0x3D,0x94,0xED,0x05,0x00])
    (.mov_m8_r8_rex 0x40 (by decide) 7 (.rip 0x5ed94) (by decide) (by decide) (by decide))
    (Ops.pinned5af (σ := Slot.Mem) (by decide))

theorem at5bb (p : Horizon r k t) (run : StoreSteps) : ExecutesSite r t 0x5bb :=
  store p run (i := 0x5bb) (bs := [0x40,0x88,0x3D,0x89,0xED,0x05,0x00])
    (.mov_m8_r8_rex 0x40 (by decide) 7 (.rip 0x5ed89) (by decide) (by decide) (by decide))
    (Ops.pinned5bb (σ := Slot.Mem) (by decide))

theorem at5c2 (p : Horizon r k t) (run : StoreSteps) : ExecutesSite r t 0x5c2 :=
  store p run (i := 0x5c2) (bs := [0x88,0x2D,0x84,0xED,0x05,0x00])
    (.mov_m8_r8_norex 5 (.rip 0x5ed84) (by decide) (by decide) (by decide))
    (Ops.pinned5c2 (σ := Slot.Mem) (by decide))

theorem at5c8 (p : Horizon r k t) (run : StoreSteps) : ExecutesSite r t 0x5c8 :=
  store p run (i := 0x5c8) (bs := [0x88,0x0D,0x7F,0xED,0x05,0x00])
    (.mov_m8_r8 1 (by decide) (.rip 0x5ed7f) (by decide) (by decide) (by decide))
    (Ops.pinned5c8 (σ := Slot.Mem) (by decide))

theorem at5d5 (p : Horizon r k t) (run : StoreSteps) : ExecutesSite r t 0x5d5 :=
  store p run (i := 0x5d5) (bs := [0x88,0x0D,0x73,0xED,0x05,0x00])
    (.mov_m8_r8 1 (by decide) (.rip 0x5ed73) (by decide) (by decide) (by decide))
    (Ops.pinned5d5 (σ := Slot.Mem) (by decide))

theorem at5db (p : Horizon r k t) (run : StoreSteps) : ExecutesSite r t 0x5db :=
  store p run (i := 0x5db) (bs := [0x44,0x88,0x2D,0x6D,0xED,0x05,0x00])
    (.mov_m8_r8_rex 0x44 (by decide) 5 (.rip 0x5ed6d) (by decide) (by decide) (by decide))
    (Ops.pinned5db (σ := Slot.Mem) (by decide))

theorem at5fa (p : Horizon r k t) (run : StoreSteps) : ExecutesSite r t 0x5fa :=
  store p run (i := 0x5fa) (bs := [0x88,0x2D,0x50,0xED,0x05,0x00])
    (.mov_m8_r8_norex 5 (.rip 0x5ed50) (by decide) (by decide) (by decide))
    (Ops.pinned5fa (σ := Slot.Mem) (by decide))

theorem at600 (p : Horizon r k t) (run : StoreSteps) : ExecutesSite r t 0x600 :=
  store p run (i := 0x600) (bs := [0x88,0x0D,0x4B,0xED,0x05,0x00])
    (.mov_m8_r8 1 (by decide) (.rip 0x5ed4b) (by decide) (by decide) (by decide))
    (Ops.pinned600 (σ := Slot.Mem) (by decide))

theorem at606 (p : Horizon r k t) (run : StoreSteps) : ExecutesSite r t 0x606 :=
  store p run (i := 0x606) (bs := [0xC7,0x05,0x42,0xED,0x05,0x00,0x00,0x00,0x00,0x00])
    (.mov_m32_imm32 (.rip 0x5ed42) (by decide) (by decide) (by decide) 0x0)
    (Ops.pinned606 (σ := Slot.Mem) (by decide))

theorem at614 (p : Horizon r k t) (run : StoreSteps) : ExecutesSite r t 0x614 :=
  store p run (i := 0x614) (bs := [0xC7,0x05,0x38,0xED,0x05,0x00,0x02,0x04,0x05,0xB4])
    (.mov_m32_imm32 (.rip 0x5ed38) (by decide) (by decide) (by decide) 0xb4050402)
    (Ops.pinned614 (σ := Slot.Mem) (by decide))

theorem at6c6 (p : Horizon r k t) (run : StoreSteps) : ExecutesSite r t 0x6c6 :=
  store p run (i := 0x6c6) (bs := [0x66,0x89,0x05,0x85,0xEC,0x05,0x00])
    (.mov_m16_r16 0 (.rip 0x5ec85) (by decide) (by decide) (by decide))
    (Ops.pinned6c6 (σ := Slot.Mem) (by decide))

end JobChannel.HTTPS.Agent.ServiceElf.Transport.Sender
