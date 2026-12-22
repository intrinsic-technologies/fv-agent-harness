import Harness.Proofs.ProcessTransportFormFlags
import Harness.Proofs.ProcessTransportCursorSiteResult
import Harness.Proofs.ProcessTransportBioOps
import Harness.Proofs.ProcessSlotForms

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.Bio
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView
open _root_.Harness.Proofs.ProcessSlotTransport
open JobChannel.Startup JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

variable {r : KernelRun} {k t i : Nat}

private theorem moveSite (p : Horizon r k t) (rex modrm : UInt8)
    (wide : RexWPrefix rex.toBitVec) (mode : modrmMod modrm = 3)
    (pin : Slice image i [rex,0x89,modrm])
    (length : siteLength i = 3) (flags : Enough (needed (pcAt i)) (liveOut i)) :
    ExecutesSite r t i := by
  intro j s u bytes h
  have eq := h.bytes pin length
  subst bytes
  have out := movRRStep (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    rex modrm wide mode (bootPin r) (p.cov.mono h.lt)
    h.before.user h.user h.event h.before.clear h.before.mapped h.ready h.before.agree h.code h.step
  refine SiteOutput.ofAfter out ?_
  intro bit live
  change knownAt s.RIP bit = true
  rw [h.ip]
  exact flags.bit live

theorem sitec3c (p : Horizon r k t) : ExecutesSite r t 0xc3c :=
  moveSite p 0x48 0xe5 (by decide) (by decide)
    (Ops.pinnedc3c (σ := Slot.Mem) (by decide)) rfl (by decide)

theorem sitec49 (p : Horizon r k t) : ExecutesSite r t 0xc49 :=
  moveSite p 0x49 0xf6 (by decide) (by decide)
    (Ops.pinnedc49 (σ := Slot.Mem) (by decide)) rfl (by decide)

theorem sitec55 (p : Horizon r k t) : ExecutesSite r t 0xc55 :=
  moveSite p 0x48 0xfa (by decide) (by decide)
    (Ops.pinnedc55 (σ := Slot.Mem) (by decide)) rfl (by decide)

theorem sitec58 (p : Horizon r k t) : ExecutesSite r t 0xc58 := by
  intro j s u bytes h
  have pin : Slice image 0xc58 [0x48, 0x8B, 0x3D, 0x41, 0xE6, 0x02, 0x00] :=
    Ops.pinnedc58 (σ := Slot.Mem) (by decide)
  have eq := h.bytes pin
  subst bytes
  have operand : OperandBytes s ((AddrMode.rip 0x2e641).addr s (pcAt 0xc58 + 7)) 8 :=
    h.operand
  have out := loadStep (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u) (homeP := Slot.home)
    (by intro v _; unfold Window.base RingThree.word slotByte; rw [BitVec.ofNat_add]; rfl)
    0x48 (by decide) 7 (.rip 0x2e641) (by decide) (by decide) (by decide)
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.root h.before.mapped h.ready h.before.agree h.code
    ⟨rfl, by rw [h.ip]; exact operand.perms.1⟩ h.step
  exact SiteOutput.ofAfter out ((FlagSet.empty _).project (by decide))

theorem sitec71 (p : Horizon r k t) : ExecutesSite r t 0xc71 :=
  moveSite p 0x4d 0xf4 (by decide) (by decide)
    (Ops.pinnedc71 (σ := Slot.Mem) (by decide)) rfl (by decide)

theorem sitec7e (p : Horizon r k t) : ExecutesSite r t 0xc7e :=
  moveSite p 0x49 0xcf (by decide) (by decide)
    (Ops.pinnedc7e (σ := Slot.Mem) (by decide)) rfl (by decide)

theorem sitec84 (p : Horizon r k t) : ExecutesSite r t 0xc84 :=
  moveSite p 0x48 0xd3 (by decide) (by decide)
    (Ops.pinnedc84 (σ := Slot.Mem) (by decide)) rfl (by decide)

theorem sitec8b (p : Horizon r k t) : ExecutesSite r t 0xc8b :=
  moveSite p 0x4c 0xe2 (by decide) (by decide)
    (Ops.pinnedc8b (σ := Slot.Mem) (by decide)) rfl (by decide)

theorem siteca6 (p : Horizon r k t) : ExecutesSite r t 0xca6 := by
  intro j s u bytes h
  have pin : Slice image 0xca6 [0x48, 0x8B, 0x3D, 0xF3, 0xE5, 0x02, 0x00] :=
    Ops.pinnedca6 (σ := Slot.Mem) (by decide)
  have eq := h.bytes pin
  subst bytes
  have operand : OperandBytes s ((AddrMode.rip 0x2e5f3).addr s (pcAt 0xca6 + 7)) 8 :=
    h.operand
  have out := loadStep (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u) (homeP := Slot.home)
    (by intro v _; unfold Window.base RingThree.word slotByte; rw [BitVec.ofNat_add]; rfl)
    0x48 (by decide) 7 (.rip 0x2e5f3) (by decide) (by decide) (by decide)
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.root h.before.mapped h.ready h.before.agree h.code
    ⟨rfl, by rw [h.ip]; exact operand.perms.1⟩ h.step
  exact SiteOutput.ofAfter out ((FlagSet.empty _).project (by decide))

theorem sitecc4 (p : Horizon r k t) : ExecutesSite r t 0xcc4 :=
  moveSite p 0x4c 0xf9 (by decide) (by decide)
    (Ops.pinnedcc4 (σ := Slot.Mem) (by decide)) rfl (by decide)

theorem sitecc7 (p : Horizon r k t) : ExecutesSite r t 0xcc7 :=
  moveSite p 0x48 0xda (by decide) (by decide)
    (Ops.pinnedcc7 (σ := Slot.Mem) (by decide)) rfl (by decide)

theorem siteccc (p : Horizon r k t) : ExecutesSite r t 0xccc :=
  moveSite p 0x4c 0xf0 (by decide) (by decide)
    (Ops.pinnedccc (σ := Slot.Mem) (by decide)) rfl (by decide)

end JobChannel.HTTPS.Agent.ServiceElf.Transport.Bio
