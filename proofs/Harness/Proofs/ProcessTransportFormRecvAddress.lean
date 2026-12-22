import Harness.Proofs.ProcessTransportCursorSiteResult
import Harness.Proofs.ProcessTransportRecvOps
import Harness.Proofs.ProcessTransportInitOps
import Harness.Proofs.ServiceElfOpsSecure
import Harness.Proofs.ProcessSlotLeaAndImmediateMove
import Harness.Proofs.ProcessSlotRegMoveSpec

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

private theorem address (p : Horizon r k t) {bs : List UInt8}
    (pin : Slice image i bs) (run : RegMove.Step bs)
    (size : siteLength i = bs.length := by rfl)
    (mask : liveOut i = 0 := by decide) : ExecutesSite r t i := by
  intro j s u bytes h
  have eq := h.bytes pin size
  subst bytes
  have out := run (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.mapped h.ready h.before.agree h.code h.step
  apply SiteOutput.ofAfter out
  intro bit live
  rw [mask] at live
  change (0#64).getLsbD bit = true at live
  rw [BitVec.getLsbD_zero] at live
  contradiction

theorem atdff (run : RegMove.Transport) (p : Horizon r k t) : ExecutesSite r t 0xdff :=
  address p (i := 0xdff) (bs := [0x48, 0xC7, 0xC3, 0xFF, 0xFF, 0xFF, 0xFF]) (Ops.pinneddff (σ := Slot.Mem) (by decide))
    (run (.mov_r64_imm32 0x48 0xc3 (by decide) (by decide) (by decide) 0xffffffff))

theorem ate43 (p : Horizon r k t) : ExecutesSite r t 0xe43 :=
  address p (i := 0xe43) (bs := [0x48, 0x8D, 0x05, 0x87, 0x65, 0x02, 0x00]) (Ops.pinnede43 (σ := Slot.Mem) (by decide))
    (by intro home live guest w e sig b j slot s t mask; exact leaStep 0x48 (by decide) 0 (.rip 0x26587) (by decide) (by decide) (by decide))

theorem ate6e (p : Horizon r k t) : ExecutesSite r t 0xe6e :=
  address p (i := 0xe6e) (bs := [0x48, 0x8D, 0x35, 0xAB, 0xE4, 0x04, 0x00]) (Ops.pinnede6e (σ := Slot.Mem) (by decide))
    (by intro home live guest w e sig b j slot s t mask; exact leaStep 0x48 (by decide) 6 (.rip 0x4e4ab) (by decide) (by decide) (by decide))

theorem ate75 (run : RegMove.Transport) (p : Horizon r k t) : ExecutesSite r t 0xe75 :=
  address p (i := 0xe75) (bs := [0x8D, 0x3C, 0x11]) (Ops.pinnede75 (σ := Slot.Mem) (by decide))
    (run (.lea_r32 7 (.sib 1 (some 2) 0 .none) (by decide) (by decide) (by decide)))

theorem ate78 (run : RegMove.Transport) (p : Horizon r k t) : ExecutesSite r t 0xe78 :=
  address p (i := 0xe78) (bs := [0x0F, 0xB7, 0xFF]) (Ops.pinnede78 (σ := Slot.Mem) (by decide))
    (run (.movzx_r32_r16 0xff (by decide)))

theorem ate8d (run : RegMove.Transport) (p : Horizon r k t) : ExecutesSite r t 0xe8d :=
  address p (i := 0xe8d) (bs := [0x0F, 0xB7, 0xC9]) (Ops.pinnede8d (σ := Slot.Mem) (by decide))
    (run (.movzx_r32_r16 0xc9 (by decide)))

theorem atec8 (p : Horizon r k t) : ExecutesSite r t 0xec8 :=
  address p (i := 0xec8) (bs := [0xBE, 0x10, 0x00, 0x00, 0x00]) (Ops.pinnedec8 (σ := Slot.Mem) (by decide))
    (by intro home live guest w e sig b j slot s t mask; exact movR32ImmStep 0xbe (by decide) 0x10)

theorem at1ebab (p : Horizon r k t) : ExecutesSite r t 0x1ebab :=
  address p (i := 0x1ebab) (bs := [0x48, 0x89, 0xE5]) (Ops.pinned1ebab (σ := Slot.Mem) (by decide))
    (by intro home live guest w e sig b j slot s t mask; exact movRRStep 0x48 0xe5 (by decide) (by decide))

theorem at1ebae (p : Horizon r k t) : ExecutesSite r t 0x1ebae :=
  address p (i := 0x1ebae) (bs := [0xBA, 0x90, 0x01, 0x00, 0x00]) (Ops.pinned1ebae (σ := Slot.Mem) (by decide))
    (by intro home live guest w e sig b j slot s t mask; exact movR32ImmStep 0xba (by decide) 0x190)

theorem at1f270 (p : Horizon r k t) : ExecutesSite r t 0x1f270 :=
  address p (i := 0x1f270) (bs := [0x48, 0x89, 0xE5]) (Ops.pinned1f270 (σ := Slot.Mem) (by decide))
    (by intro home live guest w e sig b j slot s t mask; exact movRRStep 0x48 0xe5 (by decide) (by decide))

theorem at1f273 (p : Horizon r k t) : ExecutesSite r t 0x1f273 :=
  address p (i := 0x1f273) (bs := [0xBA, 0xD0, 0x00, 0x00, 0x00]) (Ops.pinned1f273 (σ := Slot.Mem) (by decide))
    (by intro home live guest w e sig b j slot s t mask; exact movR32ImmStep 0xba (by decide) 0xd0)

theorem at260f6 (p : Horizon r k t) : ExecutesSite r t 0x260f6 :=
  address p (i := 0x260f6) (bs := [0x48, 0x89, 0xE5]) (Ops.pinned260f6 (σ := Slot.Mem) (by decide))
    (by intro home live guest w e sig b j slot s t mask; exact movRRStep 0x48 0xe5 (by decide) (by decide))

theorem at260f9 (p : Horizon r k t) : ExecutesSite r t 0x260f9 :=
  address p (i := 0x260f9) (bs := [0xBA, 0xE8, 0x02, 0x00, 0x00]) (Ops.pinned260f9 (σ := Slot.Mem) (by decide))
    (by intro home live guest w e sig b j slot s t mask; exact movR32ImmStep 0xba (by decide) 0x2e8)

theorem at13d4 (p : Horizon r k t) : ExecutesSite r t 0x13d4 :=
  address p (i := 0x13d4) (bs := [0x48, 0x8D, 0x3D, 0x55, 0xED, 0x15, 0x00]) (Ops.pinned13d4 (σ := Slot.Mem) (by decide))
    (by intro home live guest w e sig b j slot s t mask; exact leaStep 0x48 (by decide) 7 (.rip 0x15ed55) (by decide) (by decide) (by decide))

theorem at13e0 (p : Horizon r k t) : ExecutesSite r t 0x13e0 :=
  address p (i := 0x13e0) (bs := [0x48, 0x8D, 0x3D, 0xD9, 0xEE, 0x15, 0x00]) (Ops.pinned13e0 (σ := Slot.Mem) (by decide))
    (by intro home live guest w e sig b j slot s t mask; exact leaStep 0x48 (by decide) 7 (.rip 0x15eed9) (by decide) (by decide) (by decide))

theorem at13ec (p : Horizon r k t) : ExecutesSite r t 0x13ec :=
  address p (i := 0x13ec) (bs := [0x48, 0x8D, 0x3D, 0x9D, 0xEF, 0x15, 0x00]) (Ops.pinned13ec (σ := Slot.Mem) (by decide))
    (by intro home live guest w e sig b j slot s t mask; exact leaStep 0x48 (by decide) 7 (.rip 0x15ef9d) (by decide) (by decide) (by decide))

end JobChannel.HTTPS.Agent.ServiceElf.Transport.RecvSite
