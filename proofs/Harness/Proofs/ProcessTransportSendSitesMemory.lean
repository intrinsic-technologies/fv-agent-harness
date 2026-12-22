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

private theorem slotBase (v : Nat) (_ : Window.IsMapped Slot.pages v) :
    Window.base Slot.home v = slotByte 0 v := by
  unfold Window.base RingThree.word slotByte
  rw [BitVec.ofNat_add]
  rfl

theorem at422 (p : Horizon r k t) (run : MovStoreStep) : ExecutesSite r t 0x422 := by
  intro j s u bytes h
  have pin : Slice image 0x422 [0x48,0x89,0x05,0xD7,0xDB,0x02,0x00] := (Ops.pinned422 (σ := Slot.Mem) (by decide))
  have eq := h.bytes pin
  subst bytes
  have operand : OperandBytes s ((AddrMode.rip 0x2dbd7).addr s (pcAt 0x422 + 7)) 8 := h.operand
  have out := run (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    0x48 (by decide) 0 (.rip 0x2dbd7) (by decide) (by decide) (by decide)
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.root h.before.mapped h.ready h.before.agree h.code
    ⟨rfl, by rw [h.ip]; exact operand.perms.2⟩ h.step
  exact SiteOutput.ofAfter out ((FlagSet.empty _).project (by decide))

theorem at443 (p : Horizon r k t) (run : MovStoreStep) : ExecutesSite r t 0x443 := by
  intro j s u bytes h
  have pin : Slice image 0x443 [0x48,0x89,0x55,0xB8] := (Ops.pinned443 (σ := Slot.Mem) (by decide))
  have eq := h.bytes pin
  subst bytes
  have operand : OperandBytes s ((AddrMode.base 5 (.d8 0xb8)).addr s (pcAt 0x443 + 4)) 8 := h.operand
  have out := run (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    0x48 (by decide) 2 (.base 5 (.d8 0xb8)) (by decide) (by decide) (by decide)
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.root h.before.mapped h.ready h.before.agree h.code
    ⟨rfl, by rw [h.ip]; exact operand.perms.2⟩ h.step
  exact SiteOutput.ofAfter out ((FlagSet.empty _).project (by decide))

theorem at44b (p : Horizon r k t) (run : MovStoreStep) : ExecutesSite r t 0x44b := by
  intro j s u bytes h
  have pin : Slice image 0x44b [0x48,0x89,0x45,0xC0] := (Ops.pinned44b (σ := Slot.Mem) (by decide))
  have eq := h.bytes pin
  subst bytes
  have operand : OperandBytes s ((AddrMode.base 5 (.d8 0xc0)).addr s (pcAt 0x44b + 4)) 8 := h.operand
  have out := run (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    0x48 (by decide) 0 (.base 5 (.d8 0xc0)) (by decide) (by decide) (by decide)
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.root h.before.mapped h.ready h.before.agree h.code
    ⟨rfl, by rw [h.ip]; exact operand.perms.2⟩ h.step
  exact SiteOutput.ofAfter out ((FlagSet.empty _).project (by decide))

theorem at454 (p : Horizon r k t) (run : MovStoreStep) : ExecutesSite r t 0x454 := by
  intro j s u bytes h
  have pin : Slice image 0x454 [0x48,0x89,0x45,0xB0] := (Ops.pinned454 (σ := Slot.Mem) (by decide))
  have eq := h.bytes pin
  subst bytes
  have operand : OperandBytes s ((AddrMode.base 5 (.d8 0xb0)).addr s (pcAt 0x454 + 4)) 8 := h.operand
  have out := run (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    0x48 (by decide) 0 (.base 5 (.d8 0xb0)) (by decide) (by decide) (by decide)
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.root h.before.mapped h.ready h.before.agree h.code
    ⟨rfl, by rw [h.ip]; exact operand.perms.2⟩ h.step
  exact SiteOutput.ofAfter out ((FlagSet.empty _).project (by decide))

theorem at458 (p : Horizon r k t) (run : MovStoreStep) : ExecutesSite r t 0x458 := by
  intro j s u bytes h
  have pin : Slice image 0x458 [0x48,0x89,0x4D,0xD0] := (Ops.pinned458 (σ := Slot.Mem) (by decide))
  have eq := h.bytes pin
  subst bytes
  have operand : OperandBytes s ((AddrMode.base 5 (.d8 0xd0)).addr s (pcAt 0x458 + 4)) 8 := h.operand
  have out := run (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    0x48 (by decide) 1 (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide)
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.root h.before.mapped h.ready h.before.agree h.code
    ⟨rfl, by rw [h.ip]; exact operand.perms.2⟩ h.step
  exact SiteOutput.ofAfter out ((FlagSet.empty _).project (by decide))

theorem at4af (p : Horizon r k t) : ExecutesSite r t 0x4af := by
  intro j s u bytes h
  have pin : Slice image 0x4af [0x48,0x8B,0x05,0x22,0xEE,0x02,0x00] := (Ops.pinned4af (σ := Slot.Mem) (by decide))
  have eq := h.bytes pin
  subst bytes
  have operand : OperandBytes s ((AddrMode.rip 0x2ee22).addr s (pcAt 0x4af + 7)) 8 := h.operand
  have out := loadStep (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u) (homeP := Slot.home)
    slotBase 0x48 (by decide) 0 (.rip 0x2ee22) (by decide) (by decide) (by decide)
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.root h.before.mapped h.ready h.before.agree h.code
    ⟨rfl, by rw [h.ip]; exact operand.perms.1⟩ h.step
  exact SiteOutput.ofAfter out ((FlagSet.empty _).project (by decide))

theorem at50e (p : Horizon r k t) (run : ExtendSteps) : ExecutesSite r t 0x50e := by
  intro j s u bytes h
  have pin : Slice image 0x50e [0x43,0x0F,0xB7,0x4C,0x38,0x10] := (Ops.pinned50e (σ := Slot.Mem) (by decide))
  have eq := h.bytes pin
  subst bytes
  have operand : OperandBytes s ((AddrMode.sib 8 (some 15) 0 (.d8 0x10)).addr s (pcAt 0x50e + 6)) 2 := h.operand
  have out := run.movzx_r32_m16_rex (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    0x43 (by decide) 1 (.sib 8 (some 15) 0 (.d8 0x10)) (by decide) (by decide) (by decide)
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.root h.before.mapped h.ready h.before.agree h.code
    ⟨rfl, by rw [h.ip]; exact operand.perms.1⟩ h.step
  exact SiteOutput.ofAfter out ((FlagSet.empty _).project (by decide))

theorem at54a (p : Horizon r k t) (run : ExtendSteps) : ExecutesSite r t 0x54a := by
  intro j s u bytes h
  have pin : Slice image 0x54a [0x0F,0xB7,0x0D,0x47,0xED,0x02,0x00] := (Ops.pinned54a (σ := Slot.Mem) (by decide))
  have eq := h.bytes pin
  subst bytes
  have operand : OperandBytes s ((AddrMode.rip 0x2ed47).addr s (pcAt 0x54a + 7)) 2 := h.operand
  have out := run.movzx_r32_m16 (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    1 (.rip 0x2ed47) (by decide) (by decide) (by decide)
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.root h.before.mapped h.ready h.before.agree h.code
    ⟨rfl, by rw [h.ip]; exact operand.perms.1⟩ h.step
  exact SiteOutput.ofAfter out ((FlagSet.empty _).project (by decide))

theorem at563 (p : Horizon r k t) (run : ExtendSteps) : ExecutesSite r t 0x563 := by
  intro j s u bytes h
  have pin : Slice image 0x563 [0x0F,0xB7,0x0D,0x2A,0xED,0x02,0x00] := (Ops.pinned563 (σ := Slot.Mem) (by decide))
  have eq := h.bytes pin
  subst bytes
  have operand : OperandBytes s ((AddrMode.rip 0x2ed2a).addr s (pcAt 0x563 + 7)) 2 := h.operand
  have out := run.movzx_r32_m16 (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    1 (.rip 0x2ed2a) (by decide) (by decide) (by decide)
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.root h.before.mapped h.ready h.before.agree h.code
    ⟨rfl, by rw [h.ip]; exact operand.perms.1⟩ h.step
  exact SiteOutput.ofAfter out ((FlagSet.empty _).project (by decide))

theorem at5a4 (p : Horizon r k t) (run : ReadAlu.AndR32M32) : ExecutesSite r t 0x5a4 := by
  intro j s u bytes h
  have pin : Slice image 0x5a4 [0x23,0x0D,0x62,0xF3,0x05,0x00] := (Ops.pinned5a4 (σ := Slot.Mem) (by decide))
  have eq := h.bytes pin
  subst bytes
  have operand : OperandBytes s ((AddrMode.rip 0x5f362).addr s (pcAt 0x5a4 + 6)) 4 := h.operand
  have out := run (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    1 (.rip 0x5f362) (by decide) (by decide) (by decide)
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.root h.before.mapped h.ready h.before.agree h.code
    ⟨rfl, by rw [h.ip]; exact operand.perms.1⟩ h.step
  exact SiteOutput.ofAfter out ((FlagSet.empty _).project (by decide))

theorem at5ce (p : Horizon r k t) : ExecutesSite r t 0x5ce := by
  intro j s u bytes h
  have pin : Slice image 0x5ce [0x48,0x8B,0x4D,0xB0] := (Ops.pinned5ce (σ := Slot.Mem) (by decide))
  have eq := h.bytes pin
  subst bytes
  have operand : OperandBytes s ((AddrMode.base 5 (.d8 0xb0)).addr s (pcAt 0x5ce + 4)) 8 := h.operand
  have out := loadStep (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u) (homeP := Slot.home)
    slotBase 0x48 (by decide) 1 (.base 5 (.d8 0xb0)) (by decide) (by decide) (by decide)
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.root h.before.mapped h.ready h.before.agree h.code
    ⟨rfl, by rw [h.ip]; exact operand.perms.1⟩ h.step
  exact SiteOutput.ofAfter out ((FlagSet.empty _).project (by decide))

theorem at5e7 (p : Horizon r k t) (run : ReadAlu.SubR64M64) : ExecutesSite r t 0x5e7 := by
  intro j s u bytes h
  have pin : Slice image 0x5e7 [0x48,0x2B,0x0D,0xBA,0xEC,0x02,0x00] := (Ops.pinned5e7 (σ := Slot.Mem) (by decide))
  have eq := h.bytes pin
  subst bytes
  have operand : OperandBytes s ((AddrMode.rip 0x2ecba).addr s (pcAt 0x5e7 + 7)) 8 := h.operand
  have out := run (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    0x48 (by decide) 1 (.rip 0x2ecba) (by decide) (by decide) (by decide)
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.root h.before.mapped h.ready h.before.agree h.code
    ⟨rfl, by rw [h.ip]; exact operand.perms.1⟩ h.step
  exact SiteOutput.ofAfter out ((FlagSet.empty _).project (by decide))

theorem at61e (p : Horizon r k t) : ExecutesSite r t 0x61e := by
  intro j s u bytes h
  have pin : Slice image 0x61e [0x48,0x8B,0x55,0xD0] := (Ops.pinned61e (σ := Slot.Mem) (by decide))
  have eq := h.bytes pin
  subst bytes
  have operand : OperandBytes s ((AddrMode.base 5 (.d8 0xd0)).addr s (pcAt 0x61e + 4)) 8 := h.operand
  have out := loadStep (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u) (homeP := Slot.home)
    slotBase 0x48 (by decide) 2 (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide)
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.root h.before.mapped h.ready h.before.agree h.code
    ⟨rfl, by rw [h.ip]; exact operand.perms.1⟩ h.step
  exact SiteOutput.ofAfter out ((FlagSet.empty _).project (by decide))

theorem at627 (p : Horizon r k t) : ExecutesSite r t 0x627 := by
  intro j s u bytes h
  have pin : Slice image 0x627 [0x48,0x8B,0x45,0xC0] := (Ops.pinned627 (σ := Slot.Mem) (by decide))
  have eq := h.bytes pin
  subst bytes
  have operand : OperandBytes s ((AddrMode.base 5 (.d8 0xc0)).addr s (pcAt 0x627 + 4)) 8 := h.operand
  have out := loadStep (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u) (homeP := Slot.home)
    slotBase 0x48 (by decide) 0 (.base 5 (.d8 0xc0)) (by decide) (by decide) (by decide)
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.root h.before.mapped h.ready h.before.agree h.code
    ⟨rfl, by rw [h.ip]; exact operand.perms.1⟩ h.step
  exact SiteOutput.ofAfter out ((FlagSet.empty _).project (by decide))

theorem at633 (p : Horizon r k t) : ExecutesSite r t 0x633 := by
  intro j s u bytes h
  have pin : Slice image 0x633 [0x48,0x8B,0x75,0xB8] := (Ops.pinned633 (σ := Slot.Mem) (by decide))
  have eq := h.bytes pin
  subst bytes
  have operand : OperandBytes s ((AddrMode.base 5 (.d8 0xb8)).addr s (pcAt 0x633 + 4)) 8 := h.operand
  have out := loadStep (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u) (homeP := Slot.home)
    slotBase 0x48 (by decide) 6 (.base 5 (.d8 0xb8)) (by decide) (by decide) (by decide)
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.root h.before.mapped h.ready h.before.agree h.code
    ⟨rfl, by rw [h.ip]; exact operand.perms.1⟩ h.step
  exact SiteOutput.ofAfter out ((FlagSet.empty _).project (by decide))

theorem at63c (p : Horizon r k t) : ExecutesSite r t 0x63c := by
  intro j s u bytes h
  have pin : Slice image 0x63c [0x48,0x8B,0x55,0xD0] := (Ops.pinned63c (σ := Slot.Mem) (by decide))
  have eq := h.bytes pin
  subst bytes
  have operand : OperandBytes s ((AddrMode.base 5 (.d8 0xd0)).addr s (pcAt 0x63c + 4)) 8 := h.operand
  have out := loadStep (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u) (homeP := Slot.home)
    slotBase 0x48 (by decide) 2 (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide)
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.root h.before.mapped h.ready h.before.agree h.code
    ⟨rfl, by rw [h.ip]; exact operand.perms.1⟩ h.step
  exact SiteOutput.ofAfter out ((FlagSet.empty _).project (by decide))

theorem at678 (p : Horizon r k t) (run : ExtendSteps) : ExecutesSite r t 0x678 := by
  intro j s u bytes h
  have pin : Slice image 0x678 [0x42,0x0F,0xB7,0x74,0x39,0xFF] := (Ops.pinned678 (σ := Slot.Mem) (by decide))
  have eq := h.bytes pin
  subst bytes
  have operand : OperandBytes s ((AddrMode.sib 1 (some 15) 0 (.d8 0xff)).addr s (pcAt 0x678 + 6)) 2 := h.operand
  have out := run.movzx_r32_m16_rex (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    0x42 (by decide) 6 (.sib 1 (some 15) 0 (.d8 0xff)) (by decide) (by decide) (by decide)
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.root h.before.mapped h.ready h.before.agree h.code
    ⟨rfl, by rw [h.ip]; exact operand.perms.1⟩ h.step
  exact SiteOutput.ofAfter out ((FlagSet.empty _).project (by decide))

theorem at69c (p : Horizon r k t) (run : ExtendSteps) : ExecutesSite r t 0x69c := by
  intro j s u bytes h
  have pin : Slice image 0x69c [0x43,0x0F,0xB6,0x4C,0x3C,0x21] := (Ops.pinned69c (σ := Slot.Mem) (by decide))
  have eq := h.bytes pin
  subst bytes
  have operand : OperandBytes s ((AddrMode.sib 12 (some 15) 0 (.d8 0x21)).addr s (pcAt 0x69c + 6)) 1 := h.operand
  have out := run.movzx_r32_m8_rex (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    0x43 (by decide) 1 (.sib 12 (some 15) 0 (.d8 0x21)) (by decide) (by decide) (by decide)
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.root h.before.mapped h.ready h.before.agree h.code
    ⟨rfl, by rw [h.ip]; exact operand.perms.1⟩ h.step
  exact SiteOutput.ofAfter out ((FlagSet.empty _).project (by decide))

theorem at70f (p : Horizon r k t) (run : WriteAluStep) : ExecutesSite r t 0x70f := by
  intro j s u bytes h
  have pin : Slice image 0x70f [0x48,0xFF,0x05,0xFA,0xEB,0x02,0x00] := (Ops.pinned70f (σ := Slot.Mem) (by decide))
  have eq := h.bytes pin
  subst bytes
  have operand : OperandBytes s ((AddrMode.rip 0x2ebfa).addr s (pcAt 0x70f + 7)) 8 := h.operand
  have out := run (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    .inc 0x48 (by decide) (.rip 0x2ebfa) (by decide) (by decide) (by decide)
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.root h.before.mapped h.ready h.before.agree h.code
    ⟨rfl, by rw [h.ip]; exact operand.perms.2,
      by rw [h.ip]; exact operand.perms.2.mem⟩ h.step
  exact SiteOutput.ofAfter out ((FlagSet.empty _).project (by decide))

theorem at722 (p : Horizon r k t) (run : WriteAluStep) : ExecutesSite r t 0x722 := by
  intro j s u bytes h
  have pin : Slice image 0x722 [0x48,0xFF,0x05,0xAF,0xEB,0x02,0x00] := (Ops.pinned722 (σ := Slot.Mem) (by decide))
  have eq := h.bytes pin
  subst bytes
  have operand : OperandBytes s ((AddrMode.rip 0x2ebaf).addr s (pcAt 0x722 + 7)) 8 := h.operand
  have out := run (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    .inc 0x48 (by decide) (.rip 0x2ebaf) (by decide) (by decide) (by decide)
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.root h.before.mapped h.ready h.before.agree h.code
    ⟨rfl, by rw [h.ip]; exact operand.perms.2,
      by rw [h.ip]; exact operand.perms.2.mem⟩ h.step
  exact SiteOutput.ofAfter out ((FlagSet.empty _).project (by decide))

theorem at729 (p : Horizon r k t) : ExecutesSite r t 0x729 := by
  intro j s u bytes h
  have pin : Slice image 0x729 [0x48,0x8B,0x45,0xD0] := (Ops.pinned729 (σ := Slot.Mem) (by decide))
  have eq := h.bytes pin
  subst bytes
  have operand : OperandBytes s ((AddrMode.base 5 (.d8 0xd0)).addr s (pcAt 0x729 + 4)) 8 := h.operand
  have out := loadStep (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u) (homeP := Slot.home)
    slotBase 0x48 (by decide) 0 (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide)
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.root h.before.mapped h.ready h.before.agree h.code
    ⟨rfl, by rw [h.ip]; exact operand.perms.1⟩ h.step
  exact SiteOutput.ofAfter out ((FlagSet.empty _).project (by decide))

theorem at72d (p : Horizon r k t) (run : WriteAluStep) : ExecutesSite r t 0x72d := by
  intro j s u bytes h
  have pin : Slice image 0x72d [0x48,0x01,0x05,0xCC,0xEB,0x02,0x00] := (Ops.pinned72d (σ := Slot.Mem) (by decide))
  have eq := h.bytes pin
  subst bytes
  have operand : OperandBytes s ((AddrMode.rip 0x2ebcc).addr s (pcAt 0x72d + 7)) 8 := h.operand
  have out := run (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    (.add 0) 0x48 (by decide) (.rip 0x2ebcc) (by decide) (by decide) (by decide)
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.root h.before.mapped h.ready h.before.agree h.code
    ⟨rfl, by rw [h.ip]; exact operand.perms.2,
      by rw [h.ip]; exact operand.perms.2.mem⟩ h.step
  exact SiteOutput.ofAfter out ((FlagSet.empty _).project (by decide))

end JobChannel.HTTPS.Agent.ServiceElf.Transport.Sender
