import Harness.Proofs.ProcessTransportCursorSiteResult
import Harness.Proofs.ProcessTransportRecvOps
import Harness.Proofs.ProcessSlotForms

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.RecvSite
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView
open _root_.Harness.Proofs.ProcessSlotTransport
open JobChannel.Startup JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

variable {r : KernelRun} {k t i : Nat}

private theorem mov (p : Horizon r k t) (rex modrm : UInt8)
    (pin : Slice image i [rex,0x89,modrm])
    (prefixOk : RexWPrefix rex.toBitVec := by decide)
    (mode : modrmMod modrm = 3 := by decide)
    (size : siteLength i = 3 := by rfl)
    (mask : liveOut i = needed (pcAt i) := by decide) :
    ExecutesSite r t i := by
  intro j s u bytes h
  have eq := h.bytes pin size
  subst bytes
  have out := movRRStep (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    rex modrm prefixOk mode (bootPin r)
    (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.mapped h.ready h.before.agree h.code h.step
  apply SiteOutput.ofAfter out
  rw [h.ip,mask]
  exact fun _ flag => flag

theorem atddd (p : Horizon r k t) : ExecutesSite r t 0xddd :=
  mov p 0x48 0xe5 (Ops.pinnedddd (σ := Slot.Mem) (by decide))

theorem atde7 (p : Horizon r k t) : ExecutesSite r t 0xde7 :=
  mov p 0x48 0xd3 (Ops.pinnedde7 (σ := Slot.Mem) (by decide))

theorem atdea (p : Horizon r k t) : ExecutesSite r t 0xdea :=
  mov p 0x49 0xf7 (Ops.pinneddea (σ := Slot.Mem) (by decide))

theorem atded (p : Horizon r k t) : ExecutesSite r t 0xded :=
  mov p 0x49 0xfe (Ops.pinnedded (σ := Slot.Mem) (by decide))

theorem ate59 (p : Horizon r k t) : ExecutesSite r t 0xe59 :=
  mov p 0x4c 0xfb (Ops.pinnede59 (σ := Slot.Mem) (by decide))

theorem ate97 (p : Horizon r k t) : ExecutesSite r t 0xe97 :=
  mov p 0x48 0xc1 (Ops.pinnede97 (σ := Slot.Mem) (by decide))

theorem ateda (p : Horizon r k t) : ExecutesSite r t 0xeda :=
  mov p 0x48 0xd8 (Ops.pinnededa (σ := Slot.Mem) (by decide))

end JobChannel.HTTPS.Agent.ServiceElf.Transport.RecvSite
