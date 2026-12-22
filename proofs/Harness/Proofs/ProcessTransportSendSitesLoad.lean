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

theorem at4d5 (p : Horizon r k t) (run : LoadForms) : ExecutesSite r t 0x4d5 :=
  load p run (i := 0x4d5) (bs := [0x44,0x8B,0x0D,0xB0,0xED,0x02,0x00])
    (.r32Rex 0x44 (by decide) 1 (.rip 0x2edb0) (by decide) (by decide) (by decide))
    (Ops.pinned4d5 (σ := Slot.Mem) (by decide))

theorem at4ed (p : Horizon r k t) (run : LoadForms) : ExecutesSite r t 0x4ed :=
  load p run (i := 0x4ed) (bs := [0x44,0x8B,0x15,0x9C,0xED,0x02,0x00])
    (.r32Rex 0x44 (by decide) 2 (.rip 0x2ed9c) (by decide) (by decide) (by decide))
    (Ops.pinned4ed (σ := Slot.Mem) (by decide))

theorem at576 (p : Horizon r k t) (run : LoadForms) : ExecutesSite r t 0x576 :=
  load p run (i := 0x576) (bs := [0x8B,0x55,0xCC])
    (.r32Low 2 (.base 5 (.d8 0xcc)) (by decide) (by decide) (by decide))
    (Ops.pinned576 (σ := Slot.Mem) (by decide))

theorem at640 (p : Horizon r k t) (run : LoadForms) : ExecutesSite r t 0x640 :=
  load p run (i := 0x640) (bs := [0x44,0x8B,0x0D,0x45,0xEC,0x02,0x00])
    (.r32Rex 0x44 (by decide) 1 (.rip 0x2ec45) (by decide) (by decide) (by decide))
    (Ops.pinned640 (σ := Slot.Mem) (by decide))

theorem at647 (p : Horizon r k t) (run : LoadForms) : ExecutesSite r t 0x647 :=
  load p run (i := 0x647) (bs := [0x44,0x8B,0x15,0x42,0xEC,0x02,0x00])
    (.r32Rex 0x44 (by decide) 2 (.rip 0x2ec42) (by decide) (by decide) (by decide))
    (Ops.pinned647 (σ := Slot.Mem) (by decide))

end JobChannel.HTTPS.Agent.ServiceElf.Transport.Sender
