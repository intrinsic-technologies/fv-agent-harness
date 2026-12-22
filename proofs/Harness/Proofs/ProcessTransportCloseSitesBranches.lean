import Harness.Proofs.ProcessTransportFormFlags
import Harness.Proofs.ProcessTransportConnectOps
import Harness.Proofs.ProcessSlotJumpSpec

set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView
open _root_.Harness.Proofs.ProcessSlotTransport
open JobChannel.Startup JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

variable {r : KernelRun} {k t : Nat}

theorem closebb2 (run : JccRel8Step) (p : Horizon r k t) : ExecutesSite r t 0xbb2 := by
  intro j s u bytes h
  have pin : Slice image 0xbb2 [0x75, 0x63] :=
    Ops.pinnedbb2 (σ := Slot.Mem) (by decide)
  have eq := h.bytes pin
  subst bytes
  have read : KnownCondition (knownAt s.RIP) 5 := by
    intro f hf
    change f ∈ [StatusFlag.ZF] at hf
    rw [List.mem_singleton] at hf
    rw [hf,h.ip]
    rfl
  have out := run (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    5 0x63 read (by intro _; rw [h.ip]; decide)
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.mapped h.ready h.before.agree h.code h.step
  exact SiteOutput.ofAfter out ((FlagSet.empty _).project (by decide))

theorem closebd5 (run : JccRel8Step) (p : Horizon r k t) : ExecutesSite r t 0xbd5 := by
  intro j s u bytes h
  have pin : Slice image 0xbd5 [0x74, 0x13] :=
    Ops.pinnedbd5 (σ := Slot.Mem) (by decide)
  have eq := h.bytes pin
  subst bytes
  have read : KnownCondition (knownAt s.RIP) 4 := by
    intro f hf
    change f ∈ [StatusFlag.ZF] at hf
    rw [List.mem_singleton] at hf
    rw [hf,h.ip]
    rfl
  have out := run (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    4 0x13 read (by intro _; rw [h.ip]; decide)
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.mapped h.ready h.before.agree h.code h.step
  exact SiteOutput.ofAfter out ((FlagSet.empty _).project (by decide))

theorem closebdf (run : JccRel8Step) (p : Horizon r k t) : ExecutesSite r t 0xbdf := by
  intro j s u bytes h
  have pin : Slice image 0xbdf [0x73, 0x09] :=
    Ops.pinnedbdf (σ := Slot.Mem) (by decide)
  have eq := h.bytes pin
  subst bytes
  have read : KnownCondition (knownAt s.RIP) 3 := by
    intro f hf
    change f ∈ [StatusFlag.CF] at hf
    rw [List.mem_singleton] at hf
    rw [hf,h.ip]
    rfl
  have out := run (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    3 0x9 read (by intro _; rw [h.ip]; decide)
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.mapped h.ready h.before.agree h.code h.step
  exact SiteOutput.ofAfter out ((FlagSet.empty _).project (by decide))

theorem closebe8 (run : JccRel8Step) (p : Horizon r k t) : ExecutesSite r t 0xbe8 := by
  intro j s u bytes h
  have pin : Slice image 0xbe8 [0x74, 0xdf] :=
    Ops.pinnedbe8 (σ := Slot.Mem) (by decide)
  have eq := h.bytes pin
  subst bytes
  have read : KnownCondition (knownAt s.RIP) 4 := by
    intro f hf
    change f ∈ [StatusFlag.ZF] at hf
    rw [List.mem_singleton] at hf
    rw [hf,h.ip]
    rfl
  have out := run (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    4 0xdf read (by intro _; rw [h.ip]; decide)
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.mapped h.ready h.before.agree h.code h.step
  exact SiteOutput.ofAfter out ((FlagSet.empty _).project (by decide))

theorem closebf1 (run : JccRel8Step) (p : Horizon r k t) : ExecutesSite r t 0xbf1 := by
  intro j s u bytes h
  have pin : Slice image 0xbf1 [0x74, 0x1e] :=
    Ops.pinnedbf1 (σ := Slot.Mem) (by decide)
  have eq := h.bytes pin
  subst bytes
  have read : KnownCondition (knownAt s.RIP) 4 := by
    intro f hf
    change f ∈ [StatusFlag.ZF] at hf
    rw [List.mem_singleton] at hf
    rw [hf,h.ip]
    rfl
  have out := run (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    4 0x1e read (by intro _; rw [h.ip]; decide)
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.mapped h.ready h.before.agree h.code h.step
  exact SiteOutput.ofAfter out ((FlagSet.empty _).project (by decide))

theorem closebfb (run : JccRel8Step) (p : Horizon r k t) : ExecutesSite r t 0xbfb := by
  intro j s u bytes h
  have pin : Slice image 0xbfb [0x75, 0x14] :=
    Ops.pinnedbfb (σ := Slot.Mem) (by decide)
  have eq := h.bytes pin
  subst bytes
  have read : KnownCondition (knownAt s.RIP) 5 := by
    intro f hf
    change f ∈ [StatusFlag.ZF] at hf
    rw [List.mem_singleton] at hf
    rw [hf,h.ip]
    rfl
  have out := run (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    5 0x14 read (by intro _; rw [h.ip]; decide)
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.mapped h.ready h.before.agree h.code h.step
  exact SiteOutput.ofAfter out ((FlagSet.empty _).project (by decide))

end JobChannel.HTTPS.Agent.ServiceElf.Transport
